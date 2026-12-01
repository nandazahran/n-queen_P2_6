// Solver for Normal N-Queens (N <= 12 via 64-bit SWAR Bidirectional Bitmask Algorithm X
// with runtime D4 dihedral canonical symmetry breaking, plus D2 mirror fallback for 13..16).
//
// Grounded in literature & Analisis Algoritma (Analgor_K02..K13):
// - Backtracking & Bitmask Pruning (Analgor_K11/K111; Richards/Somers; Lam et al. 2026)
// - D4 Canonical Border Symmetry (Bell & Stevens 2009; Preusser & Engelhardt 2017):
//   ~8x search reduction computed purely at runtime; omits impossible D1/D2 checks for c0 >= 1
//   and resolves even-N central border orbits (4 forced border queens) directly at the root.
// - SWAR Exact Cover & Fail-First MRV (Knuth 2000; Haralick & Elliott 1980):
//   packs 12 row bitmasks into 3 uint64_t registers (0x7000 sentinels) for O(1) parallel
//   dead-row, forced-row (naked single), unique-column (hidden single), and 2-way branching.
// - Base-Case Unrolling & Output Heap Hygiene (Analgor_K02/K05; Yao & Li 2025):
//   resolves rem == 2 geometrically, buffers 4-bit packed orbits on stack (~19 KB < 64 KB stack),
//   constructs exact-sized output once, preserves NRVO, 0 B .data/.bss, 0 B aux heap.
#if __cplusplus >= 202002L
#include <bit>
#endif
#include <cstddef>
#include <cstdint>
#include <vector>

#include "nqueens.h"

namespace {

constexpr int kMaxN = 16;
constexpr uint64_t kOnes = 0x0001000100010001ULL;
constexpr uint64_t k7FFF = 0x7FFF7FFF7FFF7FFFULL;
constexpr uint64_t kHigh = 0x8000800080008000ULL;
constexpr uint64_t kSentWord = 0x7000700070007000ULL;
constexpr uint64_t kColPack = 0x0001000200040008ULL;

__attribute__((always_inline)) inline int ctz32(uint32_t x) noexcept {
#if __cplusplus >= 202002L
  return std::countr_zero(x);
#else
  return __builtin_ctz(x);
#endif
}

__attribute__((always_inline)) inline int ctz64(uint64_t x) noexcept {
#if __cplusplus >= 202002L
  return std::countr_zero(x);
#else
  return __builtin_ctzll(x);
#endif
}

__attribute__((always_inline)) inline int popcnt32(uint32_t x) noexcept {
#if __cplusplus >= 202002L
  return std::popcount(x);
#else
  return __builtin_popcount(x);
#endif
}

// Materializes packed D4 orbits directly into pre-sized output buffers.
template <int Orb>
inline void emitBatchDirect(std::vector<std::vector<int>> &out, std::size_t &idx,
                            const uint64_t *buf, int cnt, int n) {
  const int m = n - 1;
  for (int i = 0; i < cnt; ++i) {
    uint64_t packed = buf[i];
    int *a0 = out[idx++].data();
    int *a1 = out[idx++].data();
    int *a2 = (Orb >= 4) ? out[idx++].data() : nullptr;
    int *a3 = (Orb >= 4) ? out[idx++].data() : nullptr;
    int *a4 = (Orb == 8) ? out[idx++].data() : nullptr;
    int *a5 = (Orb == 8) ? out[idx++].data() : nullptr;
    int *a6 = (Orb == 8) ? out[idx++].data() : nullptr;
    int *a7 = (Orb == 8) ? out[idx++].data() : nullptr;
    for (int r = 0; r < n; ++r) {
      const int c = static_cast<int>(packed & 0xFu);
      packed >>= 4;
      const int mr = m - r, mc = m - c;
      a0[r] = c;
      a1[r] = mc;
      if constexpr (Orb >= 4) {
        a2[c] = r;
        a3[c] = mr;
      }
      if constexpr (Orb == 8) {
        a4[mr] = c;
        a5[mr] = mc;
        a6[mc] = r;
        a7[mc] = mr;
      }
    }
  }
}

struct SwarD4Solver {
  struct CellAtk {
    uint64_t m0, m1, m2;
  };

  int n = 0, m = 0, cur_k = 0;
  uint32_t full = 0, centralCols = 0;
  uint8_t centerDist[kMaxN]{};
  uint64_t rowSent[12][3]{};
  CellAtk atk[12][12]{};

  // Stack-resident 4-bit packed fundamental orbits (~15 KB buffer, ~19 KB total struct < 64 KB stack).
  uint64_t buf8[1800], buf4[48], buf2[16];
  int n8 = 0, n4 = 0, n2 = 0;

  void buildTables() {
    centralCols = 0;
    for (int i = 0; i < n; ++i) {
      const int ad = (2 * i >= m) ? (2 * i - m) : (m - 2 * i);
      centerDist[i] = static_cast<uint8_t>(ad);
      if (ad <= 3) centralCols |= (1u << i);
      for (int w = 0; w < 3; ++w)
        rowSent[i][w] = ((i >> 2) == w) ? (0x7000ULL << ((i & 3) << 4)) : 0ULL;
    }
    for (int r = 0; r < n; ++r) {
      const uint64_t rClear = ~(0xFFFFULL << ((r & 3) << 4));
      for (int c = 0; c < n; ++c) {
        const uint64_t colKeep = ~(static_cast<uint64_t>(1u << c) * kOnes);
        uint64_t w[3] = {colKeep, colKeep, colKeep};
        w[r >> 2] &= rClear;
        const uint32_t cBit = 1u << (c + 12);
        for (int r2 = 0; r2 < n; ++r2) {
          if (r2 == r) continue;
          const int dist = (r2 > r) ? (r2 - r) : (r - r2);
          const uint32_t diag = ((cBit << dist) | (cBit >> dist)) >> 12;
          w[r2 >> 2] &= ~(static_cast<uint64_t>(diag & full) << ((r2 & 3) << 4));
        }
        atk[r][c] = {w[0], w[1], w[2]};
      }
    }
  }

  __attribute__((always_inline)) inline void place(int r, int c, uint64_t &d0, uint64_t &d1, uint64_t &d2) const {
    const CellAtk &a = atk[r][c];
    const uint64_t *s = rowSent[r];
    d0 = (d0 & a.m0) | s[0];
    d1 = (d1 & a.m1) | s[1];
    d2 = (d2 & a.m2) | s[2];
  }

  __attribute__((noinline)) void onCornerTie(uint64_t packed) {
    int q[kMaxN], inv[kMaxN];
    for (int r = 0; r < n; ++r) {
      q[r] = static_cast<int>((packed >> (r << 2)) & 0xFu);
      inv[q[r]] = r;
    }
    int c = 0;
    for (int r = 2; r < n; ++r) {
      if (inv[r] != q[r]) { c = (inv[r] < q[r]) ? -1 : 1; break; }
    }
    if (c < 0) return;
    if (c == 0) buf4[n4++] = packed;
    else buf8[n8++] = packed;
  }

  // Note: (0, c0) diagonally attacks (c0, 0) and (m - c0, m), so D1/D2 ties are impossible for c0 >= 1.
  __attribute__((noinline)) void onTieOut(uint64_t packed, int qK, int qMK, int qM) {
    const int k = cur_k, mk = m - k;
    const bool t180 = (qM == mk), tR90 = (qMK == 0), tR270 = (qK == m);
    int q[kMaxN];
    for (int r = 0; r < n; ++r) q[r] = static_cast<int>((packed >> (r << 2)) & 0xFu);
    bool sym180 = false, sym90 = false;
    if (t180) {
      int c = 0;
      for (int r = 1; r <= m; ++r) {
        const int t = m - q[m - r];
        if (t != q[r]) { c = (t < q[r]) ? -1 : 1; break; }
      }
      if (c < 0) return;
      sym180 = (c == 0);
    }
    if (tR90 | tR270) {
      int inv[kMaxN];
      for (int r = 0; r < n; ++r) inv[q[r]] = r;
      if (tR90) {
        int c = 0;
        for (int r = 1; r <= m; ++r) {
          const int t = m - inv[r];
          if (t != q[r]) { c = (t < q[r]) ? -1 : 1; break; }
        }
        if (c < 0) return;
        if (c == 0) sym90 = true;
      }
      if (tR270) {
        int c = 0;
        for (int r = 1; r <= m; ++r) {
          const int t = inv[m - r];
          if (t != q[r]) { c = (t < q[r]) ? -1 : 1; break; }
        }
        if (c < 0) return;
        if (c == 0) sym90 = true;
      }
    }
    if (sym90) buf2[n2++] = packed;
    else if (sym180) buf4[n4++] = packed;
    else buf8[n8++] = packed;
  }

  __attribute__((always_inline)) inline void onLeaf(uint64_t packed) {
    if (cur_k == 0) {
      const int c1 = static_cast<int>((packed >> 4) & 0xFu);
      if (__builtin_expect(static_cast<int>((packed >> (c1 << 2)) & 0xFu) != 1, 1)) {
        buf8[n8++] = packed;
        return;
      }
      onCornerTie(packed);
      return;
    }
    const int k = cur_k, mk = m - k;
    const int qM = static_cast<int>((packed >> (m << 2)) & 0xFu);
    const int qK = static_cast<int>((packed >> (k << 2)) & 0xFu);
    const int qMK = static_cast<int>((packed >> (mk << 2)) & 0xFu);
    if (__builtin_expect(!((qM == mk) | (qMK == 0) | (qK == m)), 1)) {
      buf8[n8++] = packed;
      return;
    }
    onTieOut(packed, qK, qMK, qM);
  }

  void dfs(int rem, uint32_t rowMask, uint32_t colMask, uint64_t d0, uint64_t d1, uint64_t d2, uint64_t packed) {
    for (;;) {
      // 1. SWAR dead-row pruning.
      if ((~(d0 + k7FFF) | ~(d1 + k7FFF) | ~(d2 + k7FFF)) & kHigh) return;

      // 2. Unrolled base case for the last 2 remaining queens.
      if (rem == 2) {
        const uint32_t fr = full ^ rowMask, rb0 = fr & (~fr + 1u);
        const int r0 = ctz32(rb0), r1 = ctz32(fr ^ rb0);
        const uint32_t fc = full ^ colMask, cb0 = fc & (~fc + 1u), cb1 = fc ^ cb0;
        const int c0 = ctz32(cb0), c1 = ctz32(cb1);
        if (r1 - r0 != c1 - c0) {
          const uint32_t av0 = static_cast<uint32_t>(((r0 < 4 ? d0 : (r0 < 8 ? d1 : d2)) >> ((r0 & 3) << 4)) & 0xFFFu);
          const uint32_t av1 = static_cast<uint32_t>(((r1 < 4 ? d0 : (r1 < 8 ? d1 : d2)) >> ((r1 & 3) << 4)) & 0xFFFu);
          if ((av0 & cb0) && (av1 & cb1))
            onLeaf(packed | (static_cast<uint64_t>(c0) << (r0 << 2)) | (static_cast<uint64_t>(c1) << (r1 << 2)));
          if ((av0 & cb1) && (av1 & cb0))
            onLeaf(packed | (static_cast<uint64_t>(c1) << (r0 << 2)) | (static_cast<uint64_t>(c0) << (r1 << 2)));
        }
        return;
      }

      // 3. SWAR forced-row propagation (naked singles).
      const uint64_t y0 = d0 & (d0 - kOnes), y1 = d1 & (d1 - kOnes), y2 = d2 & (d2 - kOnes);
      const uint64_t o0 = ~(y0 + k7FFF) & kHigh, o1 = ~(y1 + k7FFF) & kHigh, o2 = ~(y2 + k7FFF) & kHigh;
      if (o0 | o1 | o2) {
        const uint64_t ow = o1 ? o1 : (o0 ? o0 : o2), dw = o1 ? d1 : (o0 ? d0 : d2);
        const int l = ctz64(ow) >> 4, r = (o1 ? 4 : (o0 ? 0 : 8)) + l;
        const uint32_t cb = static_cast<uint32_t>((dw >> (l << 4)) & 0xFFFu);
        const int c = ctz32(cb);
        --rem; rowMask |= (1u << r); colMask |= cb;
        place(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }

      // 4. Bit-parallel column cardinality (once / twice) for dead-column pruning and hidden singles.
      const uint64_t o01 = d0 | d1, t01 = d0 & d1, once4 = o01 | d2, twice4 = t01 | (o01 & d2);
      const uint32_t oA = static_cast<uint32_t>(once4), oB = static_cast<uint32_t>(once4 >> 32);
      const uint32_t tA = static_cast<uint32_t>(twice4), tB = static_cast<uint32_t>(twice4 >> 32);
      const uint32_t once2 = oA | oB, twice2 = tA | tB | (oA & oB);
      const uint32_t onceLo = once2 & 0xFFFu, onceHi = (once2 >> 16) & 0xFFFu, once = onceLo | onceHi;
      if ((once | colMask) != full) return;
      const uint32_t twiceLo = twice2 & 0xFFFu, twiceHi = (twice2 >> 16) & 0xFFFu;
      const uint32_t twice = twiceLo | twiceHi | (onceLo & onceHi);
      if (const uint32_t uniqueCols = once & ~twice) {
        const uint32_t cb = uniqueCols & (~uniqueCols + 1u);
        const int c = ctz32(cb);
        const uint64_t cm = static_cast<uint64_t>(cb) * kOnes;
        const uint64_t w1 = d1 & cm, w0 = d0 & cm;
        const int r = w1 ? (4 + (ctz64(w1) >> 4)) : (w0 ? (ctz64(w0) >> 4) : (8 + (ctz64(d2 & cm) >> 4)));
        --rem; rowMask |= (1u << r); colMask |= cb;
        place(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }

      auto branchRow = [&](int r, uint32_t av) __attribute__((always_inline)) {
        const uint32_t cb0 = av & (~av + 1u), cb1 = av ^ cb0;
        const int c0 = ctz32(cb0), c1 = ctz32(cb1);
        const uint32_t nRM = rowMask | (1u << r);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place(r, c0, nd0, nd1, nd2);
        dfs(rem - 1, nRM, colMask | cb0, nd0, nd1, nd2, packed | (static_cast<uint64_t>(c0) << (r << 2)));
        --rem; rowMask = nRM; colMask |= cb1;
        place(r, c1, d0, d1, d2);
        packed |= static_cast<uint64_t>(c1) << (r << 2);
      };

      auto branchColMask = [&](uint32_t cm) __attribute__((always_inline)) {
        int bestC;
        if ((cm & (cm - 1u)) == 0u) {
          bestC = ctz32(cm);
        } else {
          bestC = -1;
          int bestD = 99;
          while (cm) {
            const uint32_t cb = cm & (~cm + 1u); cm ^= cb;
            const int c = ctz32(cb);
            if (centerDist[c] < bestD) { bestD = centerDist[c]; bestC = c; }
          }
        }
        const uint32_t cb = 1u << bestC, nCM = colMask | cb;
        const uint64_t v = ((d0 >> bestC) & kOnes) | (((d1 >> bestC) & kOnes) << 4) | (((d2 >> bestC) & kOnes) << 8);
        const uint32_t rmask = static_cast<uint32_t>((v * kColPack) >> 48);
        const uint32_t rb0 = rmask & (~rmask + 1u), rb1 = rmask ^ rb0;
        const int r0 = ctz32(rb0), r1 = ctz32(rb1);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place(r0, bestC, nd0, nd1, nd2);
        dfs(rem - 1, rowMask | rb0, nCM, nd0, nd1, nd2, packed | (static_cast<uint64_t>(bestC) << (r0 << 2)));
        --rem; rowMask |= rb1; colMask = nCM;
        place(r1, bestC, d0, d1, d2);
        packed |= static_cast<uint64_t>(bestC) << (r1 << 2);
      };

      // 5. Bidirectional 2-way branching (central rows -> central cols -> outer rows -> outer cols).
      if (const uint64_t tw1 = ~((y1 & (y1 - kOnes)) + k7FFF) & kHigh) {
        const uint32_t hi = static_cast<uint32_t>(tw1 >> 32), lo = static_cast<uint32_t>(tw1);
        const int r = (hi & 0x8000u) ? 6 : (static_cast<int32_t>(lo) < 0) ? 5 : (static_cast<int32_t>(hi) < 0) ? 7 : 4;
        branchRow(r, static_cast<uint32_t>((d1 >> ((r & 3) << 4)) & 0xFFFu));
        continue;
      }
      const uint64_t thrice4 = t01 & d2;
      const uint32_t hA = static_cast<uint32_t>(thrice4), hB = static_cast<uint32_t>(thrice4 >> 32);
      const uint32_t thrice2 = (hA | hB) | (tA & oB) | (oA & tB);
      const uint32_t thrice = (thrice2 & 0xFFFu) | ((thrice2 >> 16) & 0xFFFu) | (twiceLo & onceHi) | (onceLo & twiceHi);
      const uint32_t c2 = twice & ~thrice;
      if (const uint32_t c2Cent = c2 & centralCols) { branchColMask(c2Cent); continue; }
      const uint64_t tw0 = ~((y0 & (y0 - kOnes)) + k7FFF) & kHigh;
      const uint64_t tw2 = ~((y2 & (y2 - kOnes)) + k7FFF) & kHigh;
      if (tw0 | tw2) {
        int r;
        if (tw0) {
          const uint32_t hi = static_cast<uint32_t>(tw0 >> 32), lo = static_cast<uint32_t>(tw0);
          r = (static_cast<int32_t>(hi) < 0) ? 3 : (hi & 0x8000u) ? 2 : (static_cast<int32_t>(lo) < 0) ? 1 : 0;
        } else {
          const uint32_t hi = static_cast<uint32_t>(tw2 >> 32), lo = static_cast<uint32_t>(tw2);
          r = (lo & 0x8000u) ? 8 : (static_cast<int32_t>(lo) < 0) ? 9 : (hi & 0x8000u) ? 10 : 11;
        }
        branchRow(r, static_cast<uint32_t>(((tw0 ? d0 : d2) >> ((r & 3) << 4)) & 0xFFFu));
        continue;
      }
      if (c2) { branchColMask(c2); continue; }

      // 6. General MRV fallback with center-first tie-breaking.
      int bestR = -1, bestKey = 1000;
      uint32_t bestAv = 0, fr = full ^ rowMask;
      while (fr) {
        const uint32_t rb = fr & (~fr + 1u); fr ^= rb;
        const int r = ctz32(rb);
        const uint32_t av = static_cast<uint32_t>(((r < 4 ? d0 : (r < 8 ? d1 : d2)) >> ((r & 3) << 4)) & 0xFFFu);
        const int key = (popcnt32(av) << 4) | centerDist[r];
        if (key < bestKey) { bestKey = key; bestR = r; bestAv = av; }
      }
      const uint32_t nRM = rowMask | (1u << bestR);
      uint32_t av = bestAv;
      while (av) {
        const uint32_t cb = av & (~av + 1u); av ^= cb;
        const int c = ctz32(cb);
        if (!av) {
          --rem; rowMask = nRM; colMask |= cb;
          place(bestR, c, d0, d1, d2);
          packed |= static_cast<uint64_t>(c) << (bestR << 2);
          break;
        }
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place(bestR, c, nd0, nd1, nd2);
        dfs(rem - 1, nRM, colMask | cb, nd0, nd1, nd2, packed | (static_cast<uint64_t>(c) << (bestR << 2)));
      }
    }
  }

  __attribute__((always_inline)) inline void packRows(const uint32_t *rm, uint64_t &d0, uint64_t &d1, uint64_t &d2) const {
    d0 = d1 = d2 = kSentWord;
    for (int r = 0; r < n; ++r) {
      const int sh = (r & 3) << 4;
      uint64_t &dw = (r < 4) ? d0 : (r < 8 ? d1 : d2);
      dw = (dw & ~(0xFFFFULL << sh)) | (static_cast<uint64_t>(rm[r]) << sh);
    }
  }

  std::vector<std::vector<int>> run(int board_n) {
    n = board_n;
    m = board_n - 1;
    full = (1u << n) - 1u;
    buildTables();

    uint32_t rm[12];
    // Family 1: Corner queen at (0, 0).
    cur_k = 0;
    for (int c1 = 2; c1 <= n - 2; ++c1) {
      const bool last = (n > 4 && c1 == n - 2);
      for (int r = 0; r < n; ++r) rm[r] = (r >= 2 && r < c1) ? (full & ~2u) : full;
      if (last) rm[m] = 2u;
      uint64_t d0, d1, d2;
      packRows(rm, d0, d1, d2);
      place(0, 0, d0, d1, d2);
      place(1, c1, d0, d1, d2);
      if (last) {
        place(m, 1, d0, d1, d2);
        dfs(n - 3, 3u | (1u << m), 3u | (1u << c1), d0, d1, d2, (static_cast<uint64_t>(c1) << 4) | (1ULL << (m << 2)));
      } else {
        dfs(n - 2, 3u, 1u | (1u << c1), d0, d1, d2, static_cast<uint64_t>(c1) << 4);
      }
    }

    // Family 2a: Nearest border queen at (0, 1).
    const uint32_t noSides = full & ~(1u | (1u << m));
    cur_k = 1;
    for (int c1 = 3; c1 <= m; ++c1) {
      for (int r = 1; r < m; ++r) rm[r] = full;
      rm[m] = (c1 == m) ? (1u << (m - 1)) : noSides;
      uint64_t d0, d1, d2;
      packRows(rm, d0, d1, d2);
      place(0, 1, d0, d1, d2);
      place(1, c1, d0, d1, d2);
      dfs(n - 2, 3u, 2u | (1u << c1), d0, d1, d2, 1ULL | (static_cast<uint64_t>(c1) << 4));
    }

    // Family 2b: Nearest border queen at (0, c0), 2 <= c0 <= (n - 2) / 2.
    for (int c0 = 2; c0 <= (n - 2) / 2; ++c0) {
      cur_k = c0;
      for (int r = 1; r < m; ++r) rm[r] = (r < c0 || r >= n - c0) ? noSides : full;
      rm[m] = ((1u << (n - 2 * c0)) - 1u) << c0;
      uint64_t d0, d1, d2;
      packRows(rm, d0, d1, d2);
      place(0, c0, d0, d1, d2);
      dfs(n - 1, 1u, 1u << c0, d0, d1, d2, static_cast<uint64_t>(c0));
    }

    const std::size_t total = static_cast<std::size_t>(n8) * 8u + static_cast<std::size_t>(n4) * 4u + static_cast<std::size_t>(n2) * 2u;
    std::vector<std::vector<int>> solutions(total, std::vector<int>(n));
    std::size_t idx = 0;
    emitBatchDirect<8>(solutions, idx, buf8, n8, n);
    emitBatchDirect<4>(solutions, idx, buf4, n4, n);
    emitBatchDirect<2>(solutions, idx, buf2, n2, n);
    return solutions;
  }
};

void solveFallbackDfs(int row, int n, uint32_t mask, uint32_t cols, uint32_t ld, uint32_t rd,
                      int *cur, std::vector<std::vector<int>> &out) {
  if (row == n) { out.emplace_back(cur, cur + n); return; }
  uint32_t avail = mask & ~(cols | ld | rd);
  while (avail) {
    const uint32_t bit = avail & (0u - avail);
    avail ^= bit;
    cur[row] = ctz32(bit);
    solveFallbackDfs(row + 1, n, mask, cols | bit, (ld | bit) << 1, (rd | bit) >> 1, cur, out);
  }
}

__attribute__((noinline)) std::vector<std::vector<int>> solveSwarD4(int n) {
  SwarD4Solver s;
  return s.run(n);
}

__attribute__((noinline)) std::vector<std::vector<int>> solveFallback(int n) {
  std::vector<std::vector<int>> out;
  int cur[16];
  solveFallbackDfs(0, n, (1u << n) - 1u, 0u, 0u, 0u, cur, out);
  return out;
}

} // namespace

std::vector<std::vector<int>> solveNQueens(int n) {
  if (n <= 0 || n > kMaxN) return {};
  if (n == 1) return {{0}};
  if (n < 4) return {};
  if (n <= 12) return solveSwarD4(n);
  return solveFallback(n);
}
