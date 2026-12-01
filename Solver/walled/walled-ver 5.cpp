// Walled N-Queens solver (N = 1..12):
// - W == 0 (N = 4..12): 64-bit SWAR Bidirectional Algorithm X + runtime D4 canonical symmetry (~8x reduction).
// - W >= 1: Attack-graph connected components, isolated/clique fast-paths, and CompSolver<W> (W = 1, 3):
//   row/col segment pigeonhole pruning, Tomita greedy coloring + Re-NUMBER, 1-byte packed stack-first chunks,
//   and outer-component chunk freeing during arena merge.
// - 0 B .data/.bss, no global state, Rules 1-5 compliant.
#if __cplusplus >= 202002L
#include <bit>
#endif
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

constexpr int kMaxN = 12;
constexpr int kMaxCells = 144;
constexpr int kMaxSegs = 72;

inline int popcnt32(uint32_t x) noexcept {
#if __cplusplus >= 202002L
  return std::popcount(x);
#else
  return __builtin_popcount(x);
#endif
}
inline int popcnt64(uint64_t x) noexcept {
#if __cplusplus >= 202002L
  return std::popcount(x);
#else
  return __builtin_popcountll(x);
#endif
}
inline int ctz32(uint32_t x) noexcept {
#if __cplusplus >= 202002L
  return std::countr_zero(x);
#else
  return __builtin_ctz(x);
#endif
}
inline int ctz64(uint64_t x) noexcept {
#if __cplusplus >= 202002L
  return std::countr_zero(x);
#else
  return __builtin_ctzll(x);
#endif
}
inline int clz64(uint64_t x) noexcept {
#if __cplusplus >= 202002L
  return std::countl_zero(x);
#else
  return __builtin_clzll(x);
#endif
}

inline void sortPacked(uint8_t* arr, int len) noexcept {
  for (int i = 1; i < len; ++i) {
    const uint8_t key = arr[i];
    int j = i - 1;
    while (j >= 0 && arr[j] > key) { arr[j + 1] = arr[j]; --j; }
    arr[j + 1] = key;
  }
}

// ============================================================================
// 1. Fixed-Size Bitset (1 or 3 x 64-bit words = up to 192 bits)
// ============================================================================
template <int W>
struct Bitset {
  uint64_t w[W]{};

  inline void clear() noexcept { for (int i = 0; i < W; ++i) w[i] = 0ULL; }
  inline bool any() const noexcept {
    if constexpr (W == 1) return w[0] != 0ULL;
    else return (w[0] | w[1] | w[2]) != 0ULL;
  }
  inline bool none() const noexcept { return !any(); }
  inline void set(int i) noexcept {
    if constexpr (W == 1) w[0] |= (1ULL << i);
    else w[i >> 6] |= (1ULL << (i & 63));
  }
  inline void reset(int i) noexcept {
    if constexpr (W == 1) w[0] &= ~(1ULL << i);
    else w[i >> 6] &= ~(1ULL << (i & 63));
  }
  inline int popcount() const noexcept {
    if constexpr (W == 1) return popcnt64(w[0]);
    else return popcnt64(w[0]) + popcnt64(w[1]) + popcnt64(w[2]);
  }
  inline bool isSingle() const noexcept {
    if constexpr (W == 1) return w[0] != 0ULL && (w[0] & (w[0] - 1ULL)) == 0ULL;
    else return popcount() == 1;
  }
  inline int lsb() const noexcept {
    if constexpr (W == 1) return ctz64(w[0]);
    else return w[0] ? ctz64(w[0]) : (w[1] ? 64 + ctz64(w[1]) : 128 + ctz64(w[2]));
  }
  inline int msb() const noexcept {
    if constexpr (W == 1) return 63 - clz64(w[0]);
    else return w[2] ? 191 - clz64(w[2]) : (w[1] ? 127 - clz64(w[1]) : 63 - clz64(w[0]));
  }
  inline Bitset operator&(const Bitset& o) const noexcept {
    Bitset r; for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i]; return r;
  }
  inline Bitset andNot(const Bitset& o) const noexcept {
    Bitset r; for (int i = 0; i < W; ++i) r.w[i] = w[i] & ~o.w[i]; return r;
  }
  inline Bitset& operator&=(const Bitset& o) noexcept {
    for (int i = 0; i < W; ++i) w[i] &= o.w[i]; return *this;
  }
  inline Bitset& operator|=(const Bitset& o) noexcept {
    for (int i = 0; i < W; ++i) w[i] |= o.w[i]; return *this;
  }
  inline void andNotEq(const Bitset& o) noexcept {
    for (int i = 0; i < W; ++i) w[i] &= ~o.w[i];
  }
};

// ============================================================================
// 2. W == 0 Fast-Path: 64-bit SWAR Bidirectional AlgX + D4 Symmetry (N = 4..12)
// ============================================================================
struct SwarNoWallD4 {
  static constexpr uint64_t kOnes = 0x0001000100010001ULL;
  static constexpr uint64_t k7FFF = 0x7FFF7FFF7FFF7FFFULL;
  static constexpr uint64_t kHigh = 0x8000800080008000ULL;
  static constexpr uint64_t kSentWord = 0x7000700070007000ULL;
  static constexpr uint64_t kColPack = 0x0001000200040008ULL;
  struct CellAtk { uint64_t m0, m1, m2; };

  int n = 0, m = 0, cur_k = 0;
  uint32_t full = 0, centralCols = 0;
  uint8_t centerDist[kMaxN];
  uint64_t rowSent[kMaxN][3];
  CellAtk atk[kMaxN][kMaxN];
  uint64_t buf8[1856], buf4[48], buf2[16];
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
    uint64_t sAtk[23][3], dAtk[23][3];
    const int nDiag = 2 * n - 1;
    for (int s = 0; s < nDiag; ++s) {
      uint64_t sw[3] = {~0ULL, ~0ULL, ~0ULL}, dw[3] = {~0ULL, ~0ULL, ~0ULL};
      for (int r = 0; r < n; ++r) {
        const int sh = (r & 3) << 4, w = r >> 2, cs = s - r, cd = s - m + r;
        if (static_cast<unsigned>(cs) < static_cast<unsigned>(n)) sw[w] &= ~(1ULL << (sh + cs));
        if (static_cast<unsigned>(cd) < static_cast<unsigned>(n)) dw[w] &= ~(1ULL << (sh + cd));
      }
      sAtk[s][0] = sw[0]; sAtk[s][1] = sw[1]; sAtk[s][2] = sw[2];
      dAtk[s][0] = dw[0]; dAtk[s][1] = dw[1]; dAtk[s][2] = dw[2];
    }
    for (int c = 0; c < n; ++c) {
      const uint64_t colKeep = ~(static_cast<uint64_t>(1u << c) * kOnes);
      for (int r = 0; r < n; ++r) {
        const int s = r + c, d = c - r + m;
        CellAtk a = {colKeep & sAtk[s][0] & dAtk[d][0],
                     colKeep & sAtk[s][1] & dAtk[d][1],
                     colKeep & sAtk[s][2] & dAtk[d][2]};
        const uint64_t rc = ~(0xFFFFULL << ((r & 3) << 4));
        if (r < 4) a.m0 &= rc; else if (r < 8) a.m1 &= rc; else a.m2 &= rc;
        atk[r][c] = a;
      }
    }
  }

  inline void place(int r, int c, uint64_t& d0, uint64_t& d1, uint64_t& d2) const {
    const CellAtk& a = atk[r][c];
    const uint64_t* s = rowSent[r];
    d0 = (d0 & a.m0) | s[0]; d1 = (d1 & a.m1) | s[1]; d2 = (d2 & a.m2) | s[2];
  }

  template <typename Fn>
  static int cmpT(const int* q, int start, int n, Fn fn) {
    for (int r = start; r < n; ++r) { const int t = fn(r); if (t != q[r]) return (t < q[r]) ? -1 : 1; }
    return 0;
  }

  __attribute__((noinline)) void onCornerTie(uint64_t packed) {
    int q[kMaxN], inv[kMaxN];
    for (int r = 0; r < n; ++r) { q[r] = static_cast<int>((packed >> (r << 2)) & 0xFu); inv[q[r]] = r; }
    const int c = cmpT(q, 2, n, [&](int r) { return inv[r]; });
    if (c < 0) return;
    if (c == 0) buf4[n4++] = packed; else buf8[n8++] = packed;
  }

  __attribute__((noinline)) void onTieOut(uint64_t packed, int qK, int qMK, int qM) {
    const int k = cur_k, mk = m - k;
    const bool t180 = (qM == mk), tR90 = (qMK == 0), tR270 = (qK == m);
    int q[kMaxN];
    for (int r = 0; r < n; ++r) q[r] = static_cast<int>((packed >> (r << 2)) & 0xFu);
    bool sym180 = false, sym90 = false;
    if (t180) { const int c = cmpT(q, 1, n, [&](int r) { return m - q[m - r]; }); if (c < 0) return; sym180 = (c == 0); }
    if (tR90 | tR270) {
      int inv[kMaxN];
      for (int r = 0; r < n; ++r) inv[q[r]] = r;
      if (tR90) { const int c = cmpT(q, 1, n, [&](int r) { return m - inv[r]; }); if (c < 0) return; if (c == 0) sym90 = true; }
      if (tR270) { const int c = cmpT(q, 1, n, [&](int r) { return inv[m - r]; }); if (c < 0) return; if (c == 0) sym90 = true; }
    }
    if (sym90) buf2[n2++] = packed; else if (sym180) buf4[n4++] = packed; else buf8[n8++] = packed;
  }

  inline void onLeaf(uint64_t packed) {
    if (cur_k == 0) {
      const int c1 = static_cast<int>((packed >> 4) & 0xFu);
      if (__builtin_expect(static_cast<int>((packed >> (c1 << 2)) & 0xFu) != 1, 1)) buf8[n8++] = packed;
      else onCornerTie(packed);
      return;
    }
    const int k = cur_k, mk = m - k;
    const int qM = static_cast<int>((packed >> (m << 2)) & 0xFu);
    const int qK = static_cast<int>((packed >> (k << 2)) & 0xFu);
    const int qMK = static_cast<int>((packed >> (mk << 2)) & 0xFu);
    if (__builtin_expect(!((qM == mk) | (qMK == 0) | (qK == m)), 1)) buf8[n8++] = packed;
    else onTieOut(packed, qK, qMK, qM);
  }

  void dfs(int rem, uint32_t rowMask, uint32_t colMask,
           uint64_t d0, uint64_t d1, uint64_t d2, uint64_t packed) {
    for (;;) {
      if ((~(d0 + k7FFF) | ~(d1 + k7FFF) | ~(d2 + k7FFF)) & kHigh) return;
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

      const uint64_t y0 = d0 & (d0 - kOnes), y1 = d1 & (d1 - kOnes), y2 = d2 & (d2 - kOnes);
      const uint64_t o0 = ~(y0 + k7FFF) & kHigh, o1 = ~(y1 + k7FFF) & kHigh, o2 = ~(y2 + k7FFF) & kHigh;
      if (o0 | o1 | o2) {
        const uint64_t ow = o1 ? o1 : (o0 ? o0 : o2), dw = o1 ? d1 : (o0 ? d0 : d2);
        const int l = ctz64(ow) >> 4, r = (o1 ? 4 : (o0 ? 0 : 8)) + l;
        const uint32_t cb = static_cast<uint32_t>((dw >> (l << 4)) & 0xFFFu);
        const int c = ctz32(cb);
        --rem; rowMask |= (1u << r); colMask |= cb; place(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }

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
        --rem; rowMask |= (1u << r); colMask |= cb; place(r, c, d0, d1, d2);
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
        --rem; rowMask = nRM; colMask |= cb1; place(r, c1, d0, d1, d2);
        packed |= static_cast<uint64_t>(c1) << (r << 2);
      };

      auto branchColMask = [&](uint32_t cm) __attribute__((always_inline)) {
        int bestC = (cm & (cm - 1u)) == 0u ? ctz32(cm) : -1;
        if (bestC < 0) {
          for (int bestD = 99; cm;) {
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
        --rem; rowMask |= rb1; colMask = nCM; place(r1, bestC, d0, d1, d2);
        packed |= static_cast<uint64_t>(bestC) << (r1 << 2);
      };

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
      for (uint32_t av = bestAv; av;) {
        const uint32_t cb = av & (~av + 1u); av ^= cb;
        const int c = ctz32(cb);
        if (!av) { --rem; rowMask = nRM; colMask |= cb; place(bestR, c, d0, d1, d2); packed |= static_cast<uint64_t>(c) << (bestR << 2); break; }
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place(bestR, c, nd0, nd1, nd2);
        dfs(rem - 1, nRM, colMask | cb, nd0, nd1, nd2, packed | (static_cast<uint64_t>(c) << (bestR << 2)));
      }
    }
  }

  inline void packRows(const uint32_t* rm, uint64_t& d0, uint64_t& d1, uint64_t& d2) const {
    d0 = d1 = d2 = kSentWord;
    for (int r = 0; r < n; ++r) {
      const int sh = (r & 3) << 4;
      uint64_t& dw = (r < 4) ? d0 : (r < 8 ? d1 : d2);
      dw = (dw & ~(0xFFFFULL << sh)) | (static_cast<uint64_t>(rm[r]) << sh);
    }
  }

  template <int Orb>
  static void emitOrbits(std::vector<std::vector<std::pair<int, int>>>& out, const uint64_t* buf, int cnt, int n) {
    const int m = n - 1;
    std::pair<int, int> b0[kMaxN], b1[kMaxN], b2[kMaxN], b3[kMaxN], b4[kMaxN], b5[kMaxN], b6[kMaxN], b7[kMaxN];
    for (int i = 0; i < cnt; ++i) {
      uint64_t p = buf[i];
      for (int r = 0; r < n; ++r, p >>= 4) {
        const int c = static_cast<int>(p & 0xFu), mc = m - c, mr = m - r;
        b0[r] = {r, c}; b1[r] = {r, mc};
        if constexpr (Orb >= 4) { b4[c] = {c, r}; b5[c] = {c, mr}; }
        if constexpr (Orb == 8) { b2[mr] = {mr, c}; b3[mr] = {mr, mc}; b6[mc] = {mc, r}; b7[mc] = {mc, mr}; }
      }
      out.emplace_back(b0, b0 + n); out.emplace_back(b1, b1 + n);
      if constexpr (Orb >= 4) { out.emplace_back(b4, b4 + n); out.emplace_back(b5, b5 + n); }
      if constexpr (Orb == 8) {
        out.emplace_back(b2, b2 + n); out.emplace_back(b3, b3 + n);
        out.emplace_back(b6, b6 + n); out.emplace_back(b7, b7 + n);
      }
    }
  }

  std::vector<std::vector<std::pair<int, int>>> run(int board_n) {
    n = board_n; m = board_n - 1; full = (1u << n) - 1u;
    buildTables();
    uint32_t rm[kMaxN];
    cur_k = 0;
    for (int c1 = 2; c1 <= n - 2; ++c1) {
      const bool last = (n > 4 && c1 == n - 2);
      for (int r = 0; r < n; ++r) rm[r] = (r >= 2 && r < c1) ? (full & ~2u) : full;
      if (last) rm[m] = 2u;
      uint64_t d0, d1, d2; packRows(rm, d0, d1, d2);
      place(0, 0, d0, d1, d2); place(1, c1, d0, d1, d2);
      if (last) { place(m, 1, d0, d1, d2); dfs(n - 3, 3u | (1u << m), 3u | (1u << c1), d0, d1, d2, (static_cast<uint64_t>(c1) << 4) | (1ULL << (m << 2))); }
      else dfs(n - 2, 3u, 1u | (1u << c1), d0, d1, d2, static_cast<uint64_t>(c1) << 4);
    }
    const uint32_t noSides = full & ~(1u | (1u << m));
    cur_k = 1;
    for (int c1 = 3; c1 <= m; ++c1) {
      for (int r = 1; r < m; ++r) rm[r] = full;
      rm[m] = (c1 == m) ? (1u << (m - 1)) : noSides;
      uint64_t d0, d1, d2; packRows(rm, d0, d1, d2);
      place(0, 1, d0, d1, d2); place(1, c1, d0, d1, d2);
      dfs(n - 2, 3u, 2u | (1u << c1), d0, d1, d2, 1ULL | (static_cast<uint64_t>(c1) << 4));
    }
    for (int c0 = 2; c0 <= (n - 2) / 2; ++c0) {
      cur_k = c0;
      for (int r = 1; r < m; ++r) rm[r] = (r < c0 || r >= n - c0) ? noSides : full;
      rm[m] = ((1u << (n - 2 * c0)) - 1u) << c0;
      uint64_t d0, d1, d2; packRows(rm, d0, d1, d2);
      place(0, c0, d0, d1, d2);
      dfs(n - 1, 1u, 1u << c0, d0, d1, d2, static_cast<uint64_t>(c0));
    }
    const std::size_t total = static_cast<std::size_t>(n8) * 8u + static_cast<std::size_t>(n4) * 4u + static_cast<std::size_t>(n2) * 2u;
    std::vector<std::vector<std::pair<int, int>>> solutions;
    solutions.reserve(total);
    emitOrbits<8>(solutions, buf8, n8, n);
    if (n4) emitOrbits<4>(solutions, buf4, n4, n);
    if (n2) emitOrbits<2>(solutions, buf2, n2, n);
    return solutions;
  }
};

// ============================================================================
// 3. Zero-Copy Multi-Component Arena
// ============================================================================
struct MultiArena {
  static constexpr std::size_t kStackBytes = 4096;
  uint8_t stackBuf[kStackBytes];
  std::size_t stackUsed = 0;
  std::vector<std::vector<uint8_t>> chunks;

  struct Span { int16_t chunkIdx; uint32_t offset; std::size_t count; };
  struct Meta {
    uint8_t optSize;
    std::size_t count;
    Span stackSpan;
    std::size_t heapSpanStart, heapSpanCount;
  };
  Meta comps[kMaxCells];
  int compCount = 0;
  std::vector<Span> heapSpans;

  uint8_t* allocStack(std::size_t bytes, Span& s, std::size_t count) {
    if (stackUsed + bytes <= kStackBytes) {
      s = {-1, static_cast<uint32_t>(stackUsed), count};
      stackUsed += bytes;
      return stackBuf + s.offset;
    }
    s = {static_cast<int16_t>(chunks.size()), 0u, count};
    chunks.emplace_back(bytes);
    return chunks.back().data();
  }
};

// ============================================================================
// 4. Component Solver (Compact Packed Solution Chunks + Fast MIS Enumeration)
// ============================================================================
template <int W>
struct CompSolver {
  int V = 0, numRowSegs = 0, numColSegs = 0;
  uint8_t packedCoords[kMaxCells];
  Bitset<W> allVerts, nonAdj[kMaxCells], rowSegMask[kMaxSegs], colSegMask[kMaxSegs], colorScratch[kMaxSegs];

  static constexpr std::size_t kStackBytes = 4096;
  static constexpr std::size_t kChunkBytes = 2048;
  uint8_t stackSolBytes[kStackBytes];
  std::size_t stackSols = 0, stackUsed = 0, totalSols = 0;
  std::vector<std::vector<uint8_t>> heapChunks;
  std::vector<std::size_t> chunkCounts;
  int bestSize = 0;

  inline void resetSolutions(int newBest) {
    bestSize = newBest;
    stackSols = stackUsed = totalSols = 0;
    if (!heapChunks.empty()) {
      std::vector<std::vector<uint8_t>>().swap(heapChunks);
      std::vector<std::size_t>().swap(chunkCounts);
    }
  }

  inline void pushSolution(const Bitset<W>& b) {
    const std::size_t sz = static_cast<std::size_t>(bestSize);
    uint8_t* dst = nullptr;
    if (__builtin_expect(stackUsed + sz <= kStackBytes && heapChunks.empty(), 1)) {
      dst = stackSolBytes + stackUsed;
      stackUsed += sz;
      ++stackSols;
    } else {
      if (heapChunks.empty() || chunkCounts.back() * sz + sz > kChunkBytes) {
        heapChunks.emplace_back(sz > kChunkBytes ? sz : kChunkBytes);
        chunkCounts.push_back(0);
      }
      dst = heapChunks.back().data() + chunkCounts.back() * sz;
      ++chunkCounts.back();
    }
    ++totalSols;
    Bitset<W> s = b;
    for (int i = 0; i < bestSize; ++i) { const int v = s.lsb(); s.reset(v); dst[i] = packedCoords[v]; }
  }

  int improveLocalSearch(Bitset<W> I, int sz) const {
    for (bool improved = true; improved; ) {
      improved = false;
      for (Bitset<W> scanI = I; scanI.any(); ) {
        const int u = scanI.lsb(); scanI.reset(u);
        Bitset<W> avail = allVerts, others = I; others.reset(u);
        while (others.any()) { const int x = others.lsb(); others.reset(x); avail &= nonAdj[x]; }
        int fA = -1, fB = -1;
        for (Bitset<W> scan = avail; scan.any(); ) {
          const int a = scan.lsb(); scan.reset(a);
          const Bitset<W> p = avail & nonAdj[a];
          if (p.any()) { fA = a; fB = p.lsb(); break; }
        }
        if (fA != -1) {
          I.reset(u); I.set(fA); I.set(fB); ++sz;
          for (Bitset<W> ext = avail & nonAdj[fA] & nonAdj[fB]; ext.any(); ) {
            int bestV = -1, bestDeg = 1000;
            for (Bitset<W> s = ext; s.any(); ) {
              const int c = s.lsb(); s.reset(c);
              const int d = ext.andNot(nonAdj[c]).popcount();
              if (d < bestDeg) { bestDeg = d; bestV = c; }
            }
            I.set(bestV); ++sz; ext &= nonAdj[bestV];
          }
          improved = true; break;
        }
      }
    }
    return sz;
  }

  int runHeuristics() const {
    int bestLB = 1;
    Bitset<W> bestSet;
    auto evalGreedy = [&](int startV) {
      Bitset<W> rem = allVerts, I;
      int sz = 0;
      if (startV >= 0) { I.set(startV); sz = 1; rem &= nonAdj[startV]; }
      while (rem.any()) {
        int bestV = -1, bestDeg = 1000;
        for (Bitset<W> s = rem; s.any(); ) {
          const int v = s.lsb(); s.reset(v);
          const int d = rem.andNot(nonAdj[v]).popcount();
          if (d < bestDeg) { bestDeg = d; bestV = v; if (d <= 1) break; }
        }
        I.set(bestV); ++sz; rem &= nonAdj[bestV];
      }
      if (sz > bestLB) { bestLB = sz; bestSet = I; }
    };
    evalGreedy(-1);
    if (V >= 64) { for (int s = 0; s < 4; ++s) evalGreedy((s * V) / 4); }
    for (int kind = 0; kind < 2; ++kind) {
      const Bitset<W>* masks = (kind == 0) ? rowSegMask : colSegMask;
      const int nSegs = (kind == 0) ? numRowSegs : numColSegs;
      Bitset<W> rem = allVerts, I;
      int sz = 0;
      while (rem.any()) {
        int bestSegSz = 1000;
        Bitset<W> bestSeg;
        for (int s = 0; s < nSegs; ++s) {
          const Bitset<W> inter = rem & masks[s];
          if (inter.any()) {
            const int c = inter.popcount();
            if (c < bestSegSz) { bestSegSz = c; bestSeg = inter; if (c == 1) break; }
          }
        }
        int bestV = -1, bestDeg = 1000;
        while (bestSeg.any()) {
          const int v = bestSeg.lsb(); bestSeg.reset(v);
          const int d = rem.andNot(nonAdj[v]).popcount();
          if (d < bestDeg) { bestDeg = d; bestV = v; }
        }
        I.set(bestV); ++sz; rem &= nonAdj[bestV];
      }
      if (sz > bestLB) { bestLB = sz; bestSet = I; }
    }
    return improveLocalSearch(bestSet, bestLB);
  }

  void search(Bitset<W> P, Bitset<W> curSet, int curSize,
              const uint8_t* parentRowIds, int parentRowCnt,
              const uint8_t* parentColIds, int parentColCnt) {
    uint8_t rowIds[kMaxSegs], rowSzs[kMaxSegs], colIds[kMaxSegs], colSzs[kMaxSegs];
    const uint8_t *srcRow = parentRowIds, *srcCol = parentColIds;
    int srcRowCnt = parentRowCnt, srcColCnt = parentColCnt;
    int rCnt = 0, cCnt = 0, rowHist[13], colHist[13], need = 0;

    while (true) {
      if (P.none()) {
        if (curSize > bestSize) { resetSolutions(curSize); pushSolution(curSet); }
        else if (curSize == bestSize) pushSolution(curSet);
        return;
      }
      if (curSize >= bestSize) resetSolutions(curSize + 1);
      need = bestSize - curSize;
      const int pSize = P.popcount();
      if (pSize < need) return;
      if (pSize == 1) { curSet |= P; pushSolution(curSet); return; }

      auto filterSegs = [&](const Bitset<W>* masks, const uint8_t* src, int sCnt,
                            uint8_t* outIds, uint8_t* outSzs, int* hist, int& outCnt, int& minSz) {
        for (int s = 1; s <= 12; ++s) hist[s] = 0;
        outCnt = 0; minSz = 1000;
        for (int i = 0; i < sCnt; ++i) {
          const uint8_t id = src[i];
          const Bitset<W> inter = P & masks[id];
          if (inter.any()) {
            const int sz = inter.popcount();
            outIds[outCnt] = id; outSzs[outCnt] = static_cast<uint8_t>(sz); ++outCnt; ++hist[sz];
            if (sz < minSz) minSz = sz;
          }
        }
      };

      int rowMinSz;
      filterSegs(rowSegMask, srcRow, srcRowCnt, rowIds, rowSzs, rowHist, rCnt, rowMinSz);
      if (rCnt < need) return;
      if (rCnt == need && rowMinSz == 1) {
        for (int i = 0; i < rCnt; ++i) {
          if (rowSzs[i] == 1) {
            const Bitset<W> inter = P & rowSegMask[rowIds[i]];
            if (inter.none()) return;
            const int v = inter.lsb(); curSet.set(v); ++curSize; P &= nonAdj[v];
          }
        }
        srcRow = rowIds; srcRowCnt = rCnt; continue;
      }

      int colMinSz;
      filterSegs(colSegMask, srcCol, srcColCnt, colIds, colSzs, colHist, cCnt, colMinSz);
      if (cCnt < need) return;
      if (cCnt == need && colMinSz == 1) {
        for (int i = 0; i < cCnt; ++i) {
          if (colSzs[i] == 1) {
            const Bitset<W> inter = P & colSegMask[colIds[i]];
            if (inter.none()) return;
            const int v = inter.lsb(); curSet.set(v); ++curSize; P &= nonAdj[v];
          }
        }
        srcRow = rowIds; srcRowCnt = rCnt; srcCol = colIds; srcColCnt = cCnt; continue;
      }

      if (need == 1) {
        auto emitAll = [&]() {
          for (Bitset<W> rem = P; rem.any(); ) {
            const int v = rem.lsb(); rem.reset(v);
            Bitset<W> sol = curSet; sol.set(v); pushSolution(sol);
          }
        };
        if (rCnt == 1 || cCnt == 1) { emitAll(); return; }
        bool hasPair = false;
        for (Bitset<W> scan = P; scan.any(); ) {
          const int v = scan.lsb(); scan.reset(v);
          if ((P & nonAdj[v]).any()) { hasPair = true; break; }
        }
        if (!hasPair) { emitAll(); return; }
        resetSolutions(curSize + 2);
        srcRow = rowIds; srcRowCnt = rCnt; srcCol = colIds; srcColCnt = cCnt; continue;
      }

      if (need == 2 && (rCnt == 2 || cCnt == 2)) {
        const Bitset<W> s0 = (rCnt == 2) ? (P & rowSegMask[rowIds[0]]) : (P & colSegMask[colIds[0]]);
        const Bitset<W> s1 = (rCnt == 2) ? (P & rowSegMask[rowIds[1]]) : (P & colSegMask[colIds[1]]);
        for (Bitset<W> a = s0; a.any(); ) {
          const int v = a.lsb(); a.reset(v);
          for (Bitset<W> b = s1 & nonAdj[v]; b.any(); ) {
            const int u = b.lsb(); b.reset(u);
            Bitset<W> sol = curSet; sol.set(v); sol.set(u); pushSolution(sol);
          }
        }
        return;
      }
      break;
    }

    auto segSum = [&](int cnt, const int* hist) {
      int sum = 0, ns = cnt - need + 1;
      for (int s = 1; s <= 12 && ns > 0; ++s) { const int t = hist[s] < ns ? hist[s] : ns; sum += t * s; ns -= t; }
      return sum;
    };
    const int rowBranchSize = segSum(rCnt, rowHist), colBranchSize = segSum(cCnt, colHist);
    const int segCap = rowBranchSize < colBranchSize ? rowBranchSize : colBranchSize;

    Bitset<W> U = P;
    int colorBranchSize = 10000;
    const int limit = need - 1;
    if (segCap > 3) {
      int numColors = 0;
      while (numColors < limit && U.any()) {
        Bitset<W> q = U, col;
        while (q.any()) { const int v = q.lsb(); col.set(v); U.reset(v); q.reset(v); q.andNotEq(nonAdj[v]); }
        colorScratch[numColors++] = col;
      }
      if (U.none()) return;

      colorBranchSize = U.popcount();
      if (limit >= 2 && colorBranchSize <= segCap + 3) {
        Bitset<W> remU = U, nextU;
        int uc = 0;
        while (remU.any()) {
          const int v = remU.lsb(); remU.reset(v);
          bool absorbed = false;
          for (int k1 = 0; k1 < limit; ++k1) {
            const Bitset<W> conf = colorScratch[k1] & nonAdj[v];
            if (conf.none()) { colorScratch[k1].set(v); absorbed = true; break; }
            if (conf.isSingle()) {
              const int w = conf.lsb();
              for (int k2 = 0; k2 < limit; ++k2) {
                if (k2 != k1 && (colorScratch[k2] & nonAdj[w]).none()) {
                  colorScratch[k1].reset(w); colorScratch[k2].set(w); colorScratch[k1].set(v);
                  absorbed = true; break;
                }
              }
              if (absorbed) break;
            }
          }
          if (!absorbed) { nextU.set(v); if (++uc >= segCap) break; }
        }
        if (uc == 0) return;
        U = nextU; colorBranchSize = uc;
      }
    }

    auto childRecurse = [&](int v) {
      P.reset(v);
      const Bitset<W> nextP = P & nonAdj[v];
      if (curSize + 1 + nextP.popcount() < bestSize) return;
      Bitset<W> nextCur = curSet; nextCur.set(v);
      search(nextP, nextCur, curSize + 1, rowIds, rCnt, colIds, cCnt);
    };

    if (colorBranchSize < segCap) {
      for (int remU = colorBranchSize; U.any(); ) {
        if (limit + remU < bestSize - curSize) break;
        const int v = U.msb(); U.reset(v); --remU; childRecurse(v);
      }
    } else {
      const bool useRow = (rowBranchSize <= colBranchSize);
      const int nC = useRow ? rCnt : cCnt;
      const uint8_t *ids = useRow ? rowIds : colIds, *szs = useRow ? rowSzs : colSzs;
      const int* hist = useRow ? rowHist : colHist;
      const Bitset<W>* masks = useRow ? rowSegMask : colSegMask;
      uint8_t chosen[kMaxSegs];
      const int needSegs = nC - need + 1;
      int taken = 0;
      for (int s = 1; s <= 12 && taken < needSegs; ++s) {
        if (!hist[s]) continue;
        for (int i = 0; i < nC && taken < needSegs; ++i)
          if (szs[i] == s) chosen[taken++] = ids[i];
      }
      int remCliques = nC;
      for (int idx = 0; idx < taken; ++idx, --remCliques) {
        if (remCliques < bestSize - curSize) break;
        for (Bitset<W> seg = P & masks[chosen[idx]]; seg.any(); ) {
          const int v = seg.msb(); seg.reset(v); childRecurse(v);
        }
      }
    }
  }

  void setup(const int* compVerts, int compSize,
             const uint8_t* globalPacked, const Bitset<3>* globalAdj,
             const uint8_t* globalRowSeg, const uint8_t* globalColSeg) {
    V = compSize;
    int deg[kMaxCells], order[kMaxCells], cnt[48]{}, off[48];
    for (int i = 0; i < V; ++i) {
      const int d = globalAdj[compVerts[i]].popcount();
      deg[i] = d < 47 ? d : 47;
      ++cnt[deg[i]];
    }
    int acc = 0;
    for (int d = 0; d < 48; ++d) { off[d] = acc; acc += cnt[d]; }
    for (int i = 0; i < V; ++i) order[off[deg[i]]++] = i;

    int globalToNew[kMaxCells];
    for (int i = 0; i < kMaxCells; ++i) globalToNew[i] = -1;
    allVerts.clear();
    for (int i = 0; i < V; ++i) {
      allVerts.set(i);
      const int g = compVerts[order[i]];
      globalToNew[g] = i;
      packedCoords[i] = globalPacked[g];
    }
    for (int i = 0; i < V; ++i) {
      Bitset<W> adjMapped;
      for (Bitset<3> ga = globalAdj[compVerts[order[i]]]; ga.any(); ) {
        const int g = ga.lsb(); ga.reset(g);
        const int ni = globalToNew[g];
        if (ni >= 0) adjMapped.set(ni);
      }
      nonAdj[i] = allVerts.andNot(adjMapped);
      nonAdj[i].reset(i);
    }

    int rowMap[kMaxCells], colMap[kMaxCells];
    for (int i = 0; i < kMaxCells; ++i) rowMap[i] = colMap[i] = -1;
    numRowSegs = numColSegs = 0;
    for (int i = 0; i < V; ++i) {
      const int g = compVerts[order[i]];
      const int rs = globalRowSeg[g], cs = globalColSeg[g];
      if (rowMap[rs] < 0) { rowMap[rs] = numRowSegs; rowSegMask[numRowSegs++].clear(); }
      rowSegMask[rowMap[rs]].set(i);
      if (colMap[cs] < 0) { colMap[cs] = numColSegs; colSegMask[numColSegs++].clear(); }
      colSegMask[colMap[cs]].set(i);
    }

    resetSolutions(runHeuristics());
    uint8_t initRowIds[kMaxSegs], initColIds[kMaxSegs];
    for (int i = 0; i < numRowSegs; ++i) initRowIds[i] = static_cast<uint8_t>(i);
    for (int i = 0; i < numColSegs; ++i) initColIds[i] = static_cast<uint8_t>(i);
    search(allVerts, Bitset<W>{}, 0, initRowIds, numRowSegs, initColIds, numColSegs);
  }

  void moveToArena(MultiArena& arena) {
    auto& meta = arena.comps[arena.compCount++];
    meta.optSize = static_cast<uint8_t>(bestSize);
    meta.count = totalSols;
    const std::size_t q = static_cast<std::size_t>(bestSize);

    for (std::size_t i = 0; i < stackSols; ++i) sortPacked(stackSolBytes + i * q, bestSize);
    if (stackSols > 0) {
      uint8_t* dst = arena.allocStack(stackSols * q, meta.stackSpan, stackSols);
      for (std::size_t i = 0; i < stackSols * q; ++i) dst[i] = stackSolBytes[i];
    } else {
      meta.stackSpan = {-1, 0u, 0u};
    }

    meta.heapSpanStart = arena.heapSpans.size();
    meta.heapSpanCount = heapChunks.size();
    for (std::size_t c = 0; c < heapChunks.size(); ++c) {
      const std::size_t cnt = chunkCounts[c];
      for (std::size_t i = 0; i < cnt; ++i) sortPacked(heapChunks[c].data() + i * q, bestSize);
      const int16_t ci = static_cast<int16_t>(arena.chunks.size());
      arena.chunks.push_back(std::move(heapChunks[c]));
      arena.heapSpans.push_back({ci, 0u, cnt});
    }
  }

  std::vector<std::vector<std::pair<int, int>>> emitDirect() {
    std::vector<std::vector<std::pair<int, int>>> result;
    result.reserve(totalSols);
    const std::size_t q = static_cast<std::size_t>(bestSize);
    uint8_t pbuf[kMaxSegs];
    std::pair<int, int> cbuf[kMaxSegs];
    auto emitArr = [&](const uint8_t* src) {
      for (int i = 0; i < bestSize; ++i) pbuf[i] = src[i];
      sortPacked(pbuf, bestSize);
      for (int i = 0; i < bestSize; ++i) cbuf[i] = {pbuf[i] >> 4, pbuf[i] & 0xFu};
      result.emplace_back(cbuf, cbuf + bestSize);
    };
    for (std::size_t i = 0; i < stackSols; ++i) emitArr(stackSolBytes + i * q);
    for (std::size_t c = 0; c < heapChunks.size(); ++c) {
      const std::size_t cnt = chunkCounts[c];
      for (std::size_t i = 0; i < cnt; ++i) emitArr(heapChunks[c].data() + i * q);
      std::vector<uint8_t>().swap(heapChunks[c]);
    }
    return result;
  }
};

template <int W>
__attribute__((noinline)) void solveCompToArena(
    const int* compVerts, int compSize, const uint8_t* globalPacked,
    const Bitset<3>* globalAdj, const uint8_t* globalRowSeg,
    const uint8_t* globalColSeg, MultiArena& arena) {
  CompSolver<W> solver;
  solver.setup(compVerts, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);
  solver.moveToArena(arena);
}

template <int W>
__attribute__((noinline)) std::vector<std::vector<std::pair<int, int>>> solveSingleCompDirect(
    const int* compVerts, int compSize, const uint8_t* globalPacked,
    const Bitset<3>* globalAdj, const uint8_t* globalRowSeg,
    const uint8_t* globalColSeg) {
  CompSolver<W> solver;
  solver.setup(compVerts, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);
  return solver.emitDirect();
}

__attribute__((noinline)) std::vector<std::vector<std::pair<int, int>>> solveNoWalls(int n) {
  SwarNoWallD4 solver;
  return solver.run(n);
}

__attribute__((noinline)) std::vector<std::vector<std::pair<int, int>>> materializeArena(
    MultiArena& arena, uint8_t* forcedPacked, int forcedLen) {
  sortPacked(forcedPacked, forcedLen);
  if (arena.compCount == 0) {
    std::pair<int, int> outCoords[kMaxCells];
    for (int i = 0; i < forcedLen; ++i) outCoords[i] = {forcedPacked[i] >> 4, forcedPacked[i] & 0xFu};
    std::vector<std::vector<std::pair<int, int>>> out;
    out.reserve(1);
    out.emplace_back(outCoords, outCoords + forcedLen);
    return out;
  }

  // Place largest-byte component outermost (idx = 0) so its chunks can be freed immediately chunk-by-chunk.
  int bestComp = 0;
  std::size_t bestBytes = 0;
  std::size_t totalSols = 1;
  int totalQueens = forcedLen;
  for (int i = 0; i < arena.compCount; ++i) {
    totalSols *= arena.comps[i].count;
    totalQueens += arena.comps[i].optSize;
    const std::size_t bytes = arena.comps[i].count * arena.comps[i].optSize;
    if (bytes > bestBytes) { bestBytes = bytes; bestComp = i; }
  }
  if (bestComp != 0) std::swap(arena.comps[0], arena.comps[bestComp]);

  std::vector<std::vector<std::pair<int, int>>> finalSolutions;
  finalSolutions.reserve(totalSols);

  std::pair<int, int> outCoords[kMaxCells];
  auto combine = [&](auto& self, int idx, const uint8_t* prev, int offset) -> void {
    if (idx == arena.compCount) {
      for (int i = 0; i < totalQueens; ++i) outCoords[i] = {prev[i] >> 4, prev[i] & 0xFu};
      finalSolutions.emplace_back(outCoords, outCoords + totalQueens);
      return;
    }
    const auto meta = arena.comps[idx];
    const int k = meta.optSize;
    uint8_t merged[kMaxCells];
    auto emitSpan = [&](const MultiArena::Span& sp) {
      const uint8_t* ptr = (sp.chunkIdx < 0) ? (arena.stackBuf + sp.offset) : (arena.chunks[sp.chunkIdx].data() + sp.offset);
      for (std::size_t b = 0; b < sp.count; ++b, ptr += k) {
        int i = 0, j = 0, out = 0;
        while (i < offset && j < k) merged[out++] = (prev[i] <= ptr[j]) ? prev[i++] : ptr[j++];
        while (i < offset) merged[out++] = prev[i++];
        while (j < k) merged[out++] = ptr[j++];
        self(self, idx + 1, merged, out);
      }
      if (idx == 0 && sp.chunkIdx >= 0) std::vector<uint8_t>().swap(arena.chunks[sp.chunkIdx]);
    };
    if (meta.stackSpan.count > 0) emitSpan(meta.stackSpan);
    for (std::size_t s = 0; s < meta.heapSpanCount; ++s) emitSpan(arena.heapSpans[meta.heapSpanStart + s]);
  };
  combine(combine, 0, forcedPacked, forcedLen);
  return finalSolutions;
}

__attribute__((noinline)) std::vector<std::vector<std::pair<int, int>>> solveWithWalls(
    int n, const uint8_t* globalPacked, int numCells, const uint8_t cellId[12][12]) {
  Bitset<3> globalAdj[kMaxCells];
  uint8_t globalRowSeg[kMaxCells], globalColSeg[kMaxCells];

  auto linkSegment = [&](const int* ids, int cnt) {
    if (cnt <= 1) return;
    Bitset<3> segMask;
    for (int i = 0; i < cnt; ++i) segMask.set(ids[i]);
    for (int i = 0; i < cnt; ++i) {
      const int u = ids[i]; globalAdj[u] |= segMask; globalAdj[u].reset(u);
    }
  };

  int segBuf[16];
  int rowSegCount = 0;
  for (int r = 0; r < n; ++r) {
    for (int c = 0; c < n; ) {
      while (c < n && cellId[r][c] == 0xFFu) ++c;
      if (c >= n) break;
      int cnt = 0;
      while (c < n && cellId[r][c] != 0xFFu) {
        const int u = cellId[r][c++]; globalRowSeg[u] = static_cast<uint8_t>(rowSegCount); segBuf[cnt++] = u;
      }
      linkSegment(segBuf, cnt); ++rowSegCount;
    }
  }
  int colSegCount = 0;
  for (int c = 0; c < n; ++c) {
    for (int r = 0; r < n; ) {
      while (r < n && cellId[r][c] == 0xFFu) ++r;
      if (r >= n) break;
      int cnt = 0;
      while (r < n && cellId[r][c] != 0xFFu) {
        const int u = cellId[r++][c]; globalColSeg[u] = static_cast<uint8_t>(colSegCount); segBuf[cnt++] = u;
      }
      linkSegment(segBuf, cnt); ++colSegCount;
    }
  }
  for (int d = -(n - 1); d <= n - 1; ++d) {
    int r = (d >= 0) ? d : 0, c = (d >= 0) ? 0 : -d;
    while (r < n && c < n) {
      while (r < n && c < n && cellId[r][c] == 0xFFu) { ++r; ++c; }
      if (r >= n || c >= n) break;
      int cnt = 0;
      while (r < n && c < n && cellId[r][c] != 0xFFu) segBuf[cnt++] = cellId[r++][c++];
      linkSegment(segBuf, cnt);
    }
  }
  for (int s = 0; s <= 2 * (n - 1); ++s) {
    int r = (s < n) ? 0 : (s - (n - 1)), c = s - r;
    while (r < n && c >= 0) {
      while (r < n && c >= 0 && cellId[r][c] == 0xFFu) { ++r; --c; }
      if (r >= n || c < 0) break;
      int cnt = 0;
      while (r < n && c >= 0 && cellId[r][c] != 0xFFu) segBuf[cnt++] = cellId[r++][c--];
      linkSegment(segBuf, cnt);
    }
  }

  uint8_t forcedPacked[kMaxCells];
  int forcedLen = 0;
  MultiArena arena;
  Bitset<3> unvisited;
  for (int i = 0; i < numCells; ++i) unvisited.set(i);

  int queue[kMaxCells];
  while (unvisited.any()) {
    const int start = unvisited.lsb();
    unvisited.reset(start);
    if (globalAdj[start].none()) { forcedPacked[forcedLen++] = globalPacked[start]; continue; }

    int qHead = 0, qTail = 0;
    queue[qTail++] = start;
    while (qHead < qTail) {
      const int u = queue[qHead++];
      for (Bitset<3> nbrs = globalAdj[u] & unvisited; nbrs.any(); ) {
        const int v = nbrs.lsb(); nbrs.reset(v); unvisited.reset(v); queue[qTail++] = v;
      }
    }

    const int compSize = qTail;
    bool isClique = true;
    for (int i = 0; i < compSize; ++i) {
      if (globalAdj[queue[i]].popcount() != compSize - 1) { isClique = false; break; }
    }
    if (isClique) {
      auto& meta = arena.comps[arena.compCount++];
      meta.optSize = 1;
      meta.count = static_cast<std::size_t>(compSize);
      meta.heapSpanStart = meta.heapSpanCount = 0;
      uint8_t* dst = arena.allocStack(static_cast<std::size_t>(compSize), meta.stackSpan, static_cast<std::size_t>(compSize));
      for (int i = 0; i < compSize; ++i) dst[i] = globalPacked[queue[i]];
      sortPacked(dst, compSize);
      continue;
    }

    if (forcedLen == 0 && arena.compCount == 0 && unvisited.none()) {
      if (compSize <= 64) return solveSingleCompDirect<1>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);
      return solveSingleCompDirect<3>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);
    }

    if (compSize <= 64) solveCompToArena<1>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg, arena);
    else solveCompToArena<3>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg, arena);
  }

  return materializeArena(arena, forcedPacked, forcedLen);
}

}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > kMaxN || static_cast<int>(grid.size()) < n) return {};

  bool hasWall = false;
  uint8_t cellId[12][12];
  uint8_t globalPacked[kMaxCells];
  int numCells = 0;

  for (int r = 0; r < n; ++r) {
    const std::string& row = grid[r];
    for (int c = 0; c < n; ++c) {
      if (row[c] == 'W') {
        hasWall = true;
        cellId[r][c] = 0xFFu;
      } else {
        cellId[r][c] = static_cast<uint8_t>(numCells);
        globalPacked[numCells] = static_cast<uint8_t>((r << 4) | c);
        ++numCells;
      }
    }
  }

  if (numCells == 0) return {{}};
  if (numCells == 1) return {{{globalPacked[0] >> 4, globalPacked[0] & 0xFu}}};
  if (!hasWall && n >= 4) return solveNoWalls(n);
  return solveWithWalls(n, globalPacked, numCells, cellId);
}
