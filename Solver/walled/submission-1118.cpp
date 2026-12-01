// Solver for the Walled case: component-decomposed bitset Maximum Independent
// Set enumeration (branch and bound) + 64-bit SWAR D4 fast path (W == 0).
//
// Based on submission 449. Changes:
// - Dynamic decomposition (AND/OR search): when the remaining candidates of a
//   search node split into independent components, each component is solved
//   on its own and the node stores the product of their solution lists instead
//   of enumerating every combination. Enabled only for sparse conflict graphs
//   (average degree <= 11, i.e. many walls), where splits are frequent.
// - No per-board sorting of queens: the task allows any order and the harness
//   sorts each board itself outside the timed call.
// - 100% runtime search, no globals (Rules 1-5 compliant).
#if __cplusplus >= 202002L
#include <bit>
#endif
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "nqueens.h"

namespace {

__attribute__((always_inline)) inline int popcnt32(uint32_t x) noexcept {
#if __cplusplus >= 202002L
  return std::popcount(x);
#else
  return __builtin_popcount(x);
#endif
}

__attribute__((always_inline)) inline int popcnt64(uint64_t x) noexcept {
#if __cplusplus >= 202002L
  return std::popcount(x);
#else
  return __builtin_popcountll(x);
#endif
}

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

__attribute__((always_inline)) inline int clz64(uint64_t x) noexcept {
#if __cplusplus >= 202002L
  return std::countl_zero(x);
#else
  return __builtin_clzll(x);
#endif
}

// ============================================================================
// 1. Fixed-Size Bitset (1, 2, or 3 x 64-bit words = up to 192 bits)
// ============================================================================
template <int W>
struct Bitset {
  uint64_t w[W]{};

  __attribute__((always_inline)) inline void clear() noexcept {
    for (int i = 0; i < W; ++i) w[i] = 0ULL;
  }

  __attribute__((always_inline)) inline bool any() const noexcept {
    if constexpr (W == 1) return w[0] != 0ULL;
    else if constexpr (W == 2) return (w[0] | w[1]) != 0ULL;
    else return (w[0] | w[1] | w[2]) != 0ULL;
  }

  __attribute__((always_inline)) inline bool none() const noexcept { return !any(); }

  __attribute__((always_inline)) inline void set(int idx) noexcept {
    if constexpr (W == 1) w[0] |= (1ULL << idx);
    else w[idx >> 6] |= (1ULL << (idx & 63));
  }

  __attribute__((always_inline)) inline void reset(int idx) noexcept {
    if constexpr (W == 1) w[0] &= ~(1ULL << idx);
    else w[idx >> 6] &= ~(1ULL << (idx & 63));
  }

  __attribute__((always_inline)) inline int popcount() const noexcept {
    if constexpr (W == 1) return popcnt64(w[0]);
    else if constexpr (W == 2) return popcnt64(w[0]) + popcnt64(w[1]);
    else return popcnt64(w[0]) + popcnt64(w[1]) + popcnt64(w[2]);
  }

  __attribute__((always_inline)) inline bool isSingle() const noexcept {
    if constexpr (W == 1) return w[0] != 0ULL && (w[0] & (w[0] - 1ULL)) == 0ULL;
    else return popcount() == 1;
  }

  __attribute__((always_inline)) inline int lsb() const noexcept {
    if constexpr (W == 1) return ctz64(w[0]);
    else if constexpr (W == 2) return w[0] ? ctz64(w[0]) : 64 + ctz64(w[1]);
    else return w[0] ? ctz64(w[0]) : (w[1] ? 64 + ctz64(w[1]) : 128 + ctz64(w[2]));
  }

  __attribute__((always_inline)) inline int msb() const noexcept {
    if constexpr (W == 1) return 63 - clz64(w[0]);
    else if constexpr (W == 2) return w[1] ? 127 - clz64(w[1]) : 63 - clz64(w[0]);
    else return w[2] ? 191 - clz64(w[2]) : (w[1] ? 127 - clz64(w[1]) : 63 - clz64(w[0]));
  }

  __attribute__((always_inline)) inline Bitset operator&(const Bitset& o) const noexcept {
    Bitset r;
    for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i];
    return r;
  }

  __attribute__((always_inline)) inline Bitset operator|(const Bitset& o) const noexcept {
    Bitset r;
    for (int i = 0; i < W; ++i) r.w[i] = w[i] | o.w[i];
    return r;
  }

  __attribute__((always_inline)) inline Bitset andNot(const Bitset& o) const noexcept {
    Bitset r;
    for (int i = 0; i < W; ++i) r.w[i] = w[i] & ~o.w[i];
    return r;
  }

  __attribute__((always_inline)) inline Bitset& operator&=(const Bitset& o) noexcept {
    for (int i = 0; i < W; ++i) w[i] &= o.w[i];
    return *this;
  }

  __attribute__((always_inline)) inline Bitset& operator|=(const Bitset& o) noexcept {
    for (int i = 0; i < W; ++i) w[i] |= o.w[i];
    return *this;
  }

  __attribute__((always_inline)) inline void andNotEq(const Bitset& o) noexcept {
    for (int i = 0; i < W; ++i) w[i] &= ~o.w[i];
  }
};

// Maximum independent sets of one (sub)graph in factored form: plain sets plus
// products base x S1 x S2 x ..., where each Si is the SolSet of one connected
// component of the remaining graph (AND/OR decomposition).
template <int W> struct SolSet;
template <int W>
struct Prod {
  Bitset<W> base;
  std::vector<SolSet<W>> factors;
};
template <int W>
struct SolSet {
  int best = 0;
  // Plain sets go to `inl` (a caller-owned stack buffer, used by the root set)
  // until it is full, then to the heap vector `plain`.
  Bitset<W>* inl = nullptr;
  int inlCap = 0, inlCnt = 0;
  std::vector<Bitset<W>> plain;
  std::vector<Prod<W>> prods;
  void reset(int b) { best = b; inlCnt = 0; plain.clear(); prods.clear(); }
  bool empty() const { return inlCnt == 0 && plain.empty() && prods.empty(); }
  void push(const Bitset<W>& b) {
    if (inlCnt < inlCap) { inl[inlCnt++] = b; return; }
    if (inl && plain.capacity() < 512) plain.reserve(512);
    plain.push_back(b);
  }
};

template <int W>
std::size_t countSols(const SolSet<W>& s) {
  std::size_t total = static_cast<std::size_t>(s.inlCnt) + s.plain.size();
  for (const Prod<W>& p : s.prods) {
    std::size_t m = 1;
    for (const SolSet<W>& f : p.factors) m *= countSols(f);
    total += m;
  }
  return total;
}

template <int W>
struct PushSink {
  std::vector<Bitset<W>>& out;
  void operator()(const Bitset<W>& b) { out.push_back(b); }
};

// Calls sink(acc | S) for every explicit set S of the factored SolSet.
template <int W, class Sink>
void forEachSol(const SolSet<W>& s, const Bitset<W>& acc, Sink& sink) {
  for (int i = 0; i < s.inlCnt; ++i) sink(acc | s.inl[i]);
  for (const Bitset<W>& b : s.plain) sink(acc | b);
  for (const Prod<W>& p : s.prods) {
    // Factors are small components: list each one, then walk the product.
    const std::size_t k = p.factors.size();
    std::vector<std::vector<Bitset<W>>> lists(k);
    for (std::size_t i = 0; i < k; ++i) {
      PushSink<W> push{lists[i]};
      forEachSol(p.factors[i], Bitset<W>{}, push);
    }
    std::vector<std::size_t> idx(k, 0);
    for (;;) {
      Bitset<W> cur = acc | p.base;
      for (std::size_t i = 0; i < k; ++i) cur |= lists[i][idx[i]];
      sink(cur);
      std::size_t i = 0;
      while (i < k && ++idx[i] == lists[i].size()) idx[i++] = 0;
      if (i == k) break;
    }
  }
}

// ============================================================================
// 2. W == 0 Fast-Path: 64-bit SWAR Bidirectional AlgX inside D4 (N = 4..12)
// ============================================================================
struct SwarNoWallD4 {
  static constexpr int kMaxN = 12;
  static constexpr uint64_t kOnes = 0x0001000100010001ULL;
  static constexpr uint64_t k7FFF = 0x7FFF7FFF7FFF7FFFULL;
  static constexpr uint64_t kHigh = 0x8000800080008000ULL;
  static constexpr uint64_t kData = 0x0FFF0FFF0FFF0FFFULL;
  static constexpr uint64_t kSentWord = 0x7000700070007000ULL;
  static constexpr uint64_t kColPack = 0x0001000200040008ULL;

  struct CellAtk { uint64_t m0, m1, m2; };

  int n = 0, m = 0, cur_k = 0;
  uint32_t full = 0, centralCols = 0;
  uint8_t centerDist[kMaxN]{};
  uint64_t rowSent[kMaxN][3]{};
  CellAtk atk[kMaxN][kMaxN];

  uint64_t buf8[1856];
  uint64_t buf4[48];
  uint64_t buf2[16];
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
        for (int dir = -1; dir <= 1; dir += 2) {
          for (int r2 = r + dir, cl = c - 1, cr = c + 1; r2 >= 0 && r2 < n; r2 += dir, --cl, ++cr) {
            const uint32_t diag = (cl >= 0 ? (1u << cl) : 0u) | (cr < n ? (1u << cr) : 0u);
            if (!diag) break;
            w[r2 >> 2] &= ~(static_cast<uint64_t>(diag) << ((r2 & 3) << 4));
          }
        }
        atk[r][c] = {w[0], w[1], w[2]};
      }
    }
  }

  __attribute__((always_inline)) inline void place(int r, int c, uint64_t& d0, uint64_t& d1, uint64_t& d2) const {
    const CellAtk& a = atk[r][c];
    d0 = (d0 & a.m0) | rowSent[r][0];
    d1 = (d1 & a.m1) | rowSent[r][1];
    d2 = (d2 & a.m2) | rowSent[r][2];
  }

  __attribute__((always_inline)) inline void onLeaf(uint64_t packed) {
    if (cur_k == 0) { buf8[n8++] = packed; return; }
    const int k = cur_k, mk = m - k;
    const int qM = static_cast<int>((packed >> (m << 2)) & 0xFu);
    const int qK = static_cast<int>((packed >> (k << 2)) & 0xFu);
    const int qMK = static_cast<int>((packed >> (mk << 2)) & 0xFu);
    const bool t180 = (qM == mk), tD1 = (qK == 0), tR90 = (qMK == 0), tR270 = (qK == m), tD2 = (qMK == m);
    if (__builtin_expect(!(t180 | tD1 | tR90 | tR270 | tD2), 1)) { buf8[n8++] = packed; return; }
    int q[kMaxN];
    for (int r = 0; r < n; ++r) q[r] = static_cast<int>((packed >> (r << 2)) & 0xFu);
    auto cmp = [&](auto&& fn) {
      for (int r = 1; r <= m; ++r) { const int t = fn(r); if (t != q[r]) return t < q[r] ? -1 : 1; }
      return 0;
    };
    bool sym180 = false, sym90 = false;
    if (t180) { const int c = cmp([&](int r) { return m - q[m - r]; }); if (c < 0) return; sym180 = (c == 0); }
    if (tD1 | tR90 | tR270 | tD2) {
      int inv[kMaxN];
      for (int r = 0; r < n; ++r) inv[q[r]] = r;
      if (tD1 && cmp([&](int r) { return inv[r]; }) < 0) return;
      if (tR90) { const int c = cmp([&](int r) { return m - inv[r]; }); if (c < 0) return; sym90 |= (c == 0); }
      if (tR270) { const int c = cmp([&](int r) { return inv[m - r]; }); if (c < 0) return; sym90 |= (c == 0); }
      if (tD2 && cmp([&](int r) { return m - inv[m - r]; }) < 0) return;
    }
    if (sym90) buf2[n2++] = packed;
    else if (sym180) buf4[n4++] = packed;
    else buf8[n8++] = packed;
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
        const uint64_t ow = o1 ? o1 : (o0 ? o0 : o2);
        const uint64_t dw = o1 ? d1 : (o0 ? d0 : d2);
        const int l = ctz64(ow) >> 4, r = (o1 ? 4 : (o0 ? 0 : 8)) + l;
        const uint32_t cb = static_cast<uint32_t>((dw >> (l << 4)) & 0xFFFu);
        const int c = ctz32(cb);
        --rem; rowMask |= (1u << r); colMask |= cb;
        place(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }

      const uint64_t m0 = d0 & kData, m1 = d1 & kData, m2 = d2 & kData;
      const uint64_t o01 = m0 | m1, t01 = m0 & m1;
      const uint64_t once4 = o01 | m2, twice4 = t01 | (o01 & m2);
      const uint32_t oA = static_cast<uint32_t>(once4), oB = static_cast<uint32_t>(once4 >> 32);
      const uint32_t tA = static_cast<uint32_t>(twice4), tB = static_cast<uint32_t>(twice4 >> 32);
      const uint32_t once2 = oA | oB, twice2 = tA | tB | (oA & oB);
      const uint32_t onceLo = once2 & 0xFFFu, onceHi = once2 >> 16, once = onceLo | onceHi;
      if ((once | colMask) != full) return;

      const uint32_t twiceLo = twice2 & 0xFFFu, twiceHi = twice2 >> 16;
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

      auto branchRow = [&](int r, uint32_t av) {
        const uint32_t cb0 = av & (~av + 1u), cb1 = av ^ cb0;
        const int c0 = ctz32(cb0), c1 = ctz32(cb1);
        const uint32_t nRowMask = rowMask | (1u << r);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place(r, c0, nd0, nd1, nd2);
        dfs(rem - 1, nRowMask, colMask | cb0, nd0, nd1, nd2, packed | (static_cast<uint64_t>(c0) << (r << 2)));
        --rem; rowMask = nRowMask; colMask |= cb1;
        place(r, c1, d0, d1, d2);
        packed |= static_cast<uint64_t>(c1) << (r << 2);
      };

      auto branchColMask = [&](uint32_t cm) {
        int bestC = -1, bestD = 99;
        while (cm) {
          const uint32_t cb = cm & (~cm + 1u); cm ^= cb;
          const int c = ctz32(cb);
          if (centerDist[c] < bestD) { bestD = centerDist[c]; bestC = c; }
        }
        const uint32_t cb = 1u << bestC, nColMask = colMask | cb;
        const uint64_t v = ((d0 >> bestC) & kOnes) | (((d1 >> bestC) & kOnes) << 4) | (((d2 >> bestC) & kOnes) << 8);
        const uint32_t rmask = static_cast<uint32_t>((v * kColPack) >> 48);
        const uint32_t rb0 = rmask & (~rmask + 1u), rb1 = rmask ^ rb0;
        const int r0 = ctz32(rb0), r1 = ctz32(rb1);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place(r0, bestC, nd0, nd1, nd2);
        dfs(rem - 1, rowMask | rb0, nColMask, nd0, nd1, nd2, packed | (static_cast<uint64_t>(bestC) << (r0 << 2)));
        --rem; rowMask |= rb1; colMask = nColMask;
        place(r1, bestC, d0, d1, d2);
        packed |= static_cast<uint64_t>(bestC) << (r1 << 2);
      };

      if (const uint64_t tw1 = ~((y1 & (y1 - kOnes)) + k7FFF) & kHigh) {
        const int r = (tw1 & 0x0000800000000000ULL) ? 6 :
                      (tw1 & 0x0000000080000000ULL) ? 5 :
                      (tw1 & 0x8000000000000000ULL) ? 7 : 4;
        branchRow(r, static_cast<uint32_t>((d1 >> ((r & 3) << 4)) & 0xFFFu));
        continue;
      }

      const uint64_t thrice4 = t01 & m2;
      const uint32_t hA = static_cast<uint32_t>(thrice4), hB = static_cast<uint32_t>(thrice4 >> 32);
      const uint32_t thrice2 = (hA | hB) | (tA & oB) | (oA & tB);
      const uint32_t thrice = (thrice2 & 0xFFFu) | (thrice2 >> 16) | (twiceLo & onceHi) | (onceLo & twiceHi);
      const uint32_t c2 = twice & ~thrice;
      if (const uint32_t c2Cent = c2 & centralCols) { branchColMask(c2Cent); continue; }

      const uint64_t tw0 = ~((y0 & (y0 - kOnes)) + k7FFF) & kHigh;
      const uint64_t tw2 = ~((y2 & (y2 - kOnes)) + k7FFF) & kHigh;
      if (tw0 | tw2) {
        const int r = tw0
            ? ((tw0 & 0x8000000000000000ULL) ? 3 : (tw0 & 0x0000800000000000ULL) ? 2 : (tw0 & 0x0000000080000000ULL) ? 1 : 0)
            : ((tw2 & 0x0000000000008000ULL) ? 8 : (tw2 & 0x0000000080000000ULL) ? 9 : (tw2 & 0x0000800000000000ULL) ? 10 : 11);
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
      const uint32_t nRowMask = rowMask | (1u << bestR);
      uint32_t av = bestAv;
      while (av) {
        const uint32_t cb = av & (~av + 1u); av ^= cb;
        const int c = ctz32(cb);
        if (!av) {
          --rem; rowMask = nRowMask; colMask |= cb;
          place(bestR, c, d0, d1, d2);
          packed |= static_cast<uint64_t>(c) << (bestR << 2);
          break;
        }
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place(bestR, c, nd0, nd1, nd2);
        dfs(rem - 1, nRowMask, colMask | cb, nd0, nd1, nd2, packed | (static_cast<uint64_t>(c) << (bestR << 2)));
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

  std::vector<std::vector<std::pair<int, int>>> run(int board_n) {
    n = board_n; m = board_n - 1; full = (1u << n) - 1u;
    buildTables();
    uint32_t rm[kMaxN];

    cur_k = 0;
    for (int c1 = 2; c1 <= n - 2; ++c1) {
      const bool last = (n > 4 && c1 == n - 2);
      for (int r = 0; r < n; ++r) rm[r] = (r >= 2 && r < c1) ? (full & ~2u) : full;
      if (last) rm[m] = 2u;
      uint64_t d0, d1, d2;
      packRows(rm, d0, d1, d2);
      place(0, 0, d0, d1, d2); place(1, c1, d0, d1, d2);
      if (last) {
        place(m, 1, d0, d1, d2);
        dfs(n - 3, 3u | (1u << m), 3u | (1u << c1), d0, d1, d2, (static_cast<uint64_t>(c1) << 4) | (1ULL << (m << 2)));
      } else {
        dfs(n - 2, 3u, 1u | (1u << c1), d0, d1, d2, static_cast<uint64_t>(c1) << 4);
      }
    }

    const uint32_t noSides = full & ~(1u | (1u << m));
    cur_k = 1;
    for (int c1 = 3; c1 <= m; ++c1) {
      rm[0] = full;
      for (int r = 1; r < m; ++r) rm[r] = full;
      rm[m] = (c1 == m) ? (1u << (m - 1)) : noSides;
      uint64_t d0, d1, d2;
      packRows(rm, d0, d1, d2);
      place(0, 1, d0, d1, d2); place(1, c1, d0, d1, d2);
      dfs(n - 2, 3u, 2u | (1u << c1), d0, d1, d2, 1ULL | (static_cast<uint64_t>(c1) << 4));
    }

    for (int c0 = 2; c0 <= (n - 2) / 2; ++c0) {
      cur_k = c0; rm[0] = full;
      for (int r = 1; r < m; ++r) rm[r] = (r < c0 || r >= n - c0) ? noSides : full;
      rm[m] = ((1u << (n - 2 * c0)) - 1u) << c0;
      uint64_t d0, d1, d2;
      packRows(rm, d0, d1, d2);
      place(0, c0, d0, d1, d2);
      dfs(n - 1, 1u, 1u << c0, d0, d1, d2, static_cast<uint64_t>(c0));
    }

    const std::size_t total = static_cast<std::size_t>(n8) * 8u +
                              static_cast<std::size_t>(n4) * 4u +
                              static_cast<std::size_t>(n2) * 2u;
    std::vector<std::vector<std::pair<int, int>>> solutions;
    solutions.reserve(total);

    std::pair<int, int> b0[kMaxN], b1[kMaxN], b2[kMaxN], b3[kMaxN];
    std::pair<int, int> b4[kMaxN], b5[kMaxN], b6[kMaxN], b7[kMaxN];
    auto emitOrb = [&](uint64_t p, int orb) {
      for (int r = 0; r < n; ++r) {
        const int c = static_cast<int>(p & 0xFu);
        p >>= 4;
        const int mc = m - c, mr = m - r;
        b0[r] = {r, c};
        b1[r] = {r, mc};
        if (orb >= 4) {
          b4[c] = {c, r};
          b5[c] = {c, mr};
          if (orb == 8) {
            b2[mr] = {mr, c};
            b3[mr] = {mr, mc};
            b6[mc] = {mc, r};
            b7[mc] = {mc, mr};
          }
        }
      }
      solutions.emplace_back(b0, b0 + n);
      solutions.emplace_back(b1, b1 + n);
      if (orb >= 4) {
        solutions.emplace_back(b4, b4 + n);
        solutions.emplace_back(b5, b5 + n);
        if (orb == 8) {
          solutions.emplace_back(b2, b2 + n);
          solutions.emplace_back(b3, b3 + n);
          solutions.emplace_back(b6, b6 + n);
          solutions.emplace_back(b7, b7 + n);
        }
      }
    };

    for (int i = 0; i < n8; ++i) emitOrb(buf8[i], 8);
    for (int i = 0; i < n4; ++i) emitOrb(buf4[i], 4);
    for (int i = 0; i < n2; ++i) emitOrb(buf2[i], 2);
    return solutions;
  }
};

// ============================================================================
// 3. Stack-Resident Walled Component Solver (0 B aux heap for <= 128 sub-sols)
// ============================================================================
constexpr int kMaxCells = 144;
constexpr int kMaxSegs = 72;
constexpr int kStackSolCap = 128;

struct ArenaStore {
  static constexpr std::size_t kStackBytes = 4096;
  uint8_t stackBuf[kStackBytes];
  std::size_t stackUsed = 0;
  std::vector<uint8_t> heapBuf;

  struct Meta {
    uint8_t optSize;
    std::size_t count;
    bool onHeap;
    std::size_t offset;
  };
  Meta comps[kMaxCells];
  int compCount = 0;

  uint8_t* allocBlock(std::size_t bytes, Meta& meta) {
    if (stackUsed + bytes <= kStackBytes) {
      meta.onHeap = false;
      meta.offset = stackUsed;
      stackUsed += bytes;
      return stackBuf + meta.offset;
    }
    meta.onHeap = true;
    meta.offset = heapBuf.size();
    heapBuf.resize(meta.offset + bytes);
    return heapBuf.data() + meta.offset;
  }

  const uint8_t* dataPtr(const Meta& m) const noexcept {
    return m.onHeap ? (heapBuf.data() + m.offset) : (stackBuf + m.offset);
  }
};

template <int W>
struct CompSolver {
  int V = 0;
  int numRowSegs = 0;
  int numColSegs = 0;

  uint8_t packedCoords[kMaxCells];
  Bitset<W> allVerts;
  Bitset<W> nonAdj[kMaxCells];
  Bitset<W> rowSegMask[kMaxSegs];
  Bitset<W> colSegMask[kMaxSegs];
  Bitset<W> colorScratch[kMaxSegs];

  Bitset<W> stackSols[kStackSolCap];
  SolSet<W> root;

  int improveLocalSearch(Bitset<W> I, int sz) const {
    bool improved = true;
    while (improved) {
      improved = false;
      Bitset<W> scanI = I;
      while (scanI.any()) {
        const int u = scanI.lsb();
        scanI.reset(u);
        Bitset<W> avail = allVerts;
        Bitset<W> others = I;
        others.reset(u);
        while (others.any()) {
          const int x = others.lsb();
          others.reset(x);
          avail &= nonAdj[x];
        }
        Bitset<W> scan = avail;
        int fA = -1, fB = -1;
        while (scan.any()) {
          const int a = scan.lsb();
          scan.reset(a);
          const Bitset<W> p = avail & nonAdj[a];
          if (p.any()) { fA = a; fB = p.lsb(); break; }
        }
        if (fA != -1) {
          I.reset(u); I.set(fA); I.set(fB); ++sz;
          Bitset<W> ext = avail & nonAdj[fA] & nonAdj[fB];
          while (ext.any()) {
            int bestV = -1, bestDeg = 1000;
            Bitset<W> s = ext;
            while (s.any()) {
              const int c = s.lsb(); s.reset(c);
              const int d = ext.andNot(nonAdj[c]).popcount();
              if (d < bestDeg) { bestDeg = d; bestV = c; }
            }
            I.set(bestV); ++sz; ext &= nonAdj[bestV];
          }
          improved = true;
          break;
        }
      }
    }
    return sz;
  }

  int runHeuristics() const {
    int bestLB = 1;
    auto greedyStart = [&](int startV) {
      Bitset<W> rem = allVerts, I;
      int sz = 0;
      if (startV >= 0) { I.set(startV); sz = 1; rem &= nonAdj[startV]; }
      while (rem.any()) {
        int bestV = -1, bestDeg = 1000;
        Bitset<W> s = rem;
        while (s.any()) {
          const int v = s.lsb(); s.reset(v);
          const int d = rem.andNot(nonAdj[v]).popcount();
          if (d < bestDeg) { bestDeg = d; bestV = v; if (d <= 1) break; }
        }
        I.set(bestV); ++sz; rem &= nonAdj[bestV];
      }
      const int imp = improveLocalSearch(I, sz);
      if (imp > bestLB) bestLB = imp;
    };
    greedyStart(-1);
    const int starts = V < 12 ? V : 12;
    for (int s = 0; s < starts; ++s) greedyStart((s * V) / starts);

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
      const int imp = improveLocalSearch(I, sz);
      if (imp > bestLB) bestLB = imp;
    }
    return bestLB;
  }

  __attribute__((noinline)) void decompose(SolSet<W>& out, Bitset<W> P, Bitset<W> first, Bitset<W> curSet, int curSize,
                                           const uint8_t* rowIds, int rCnt, const uint8_t* colIds, int cCnt) {
    Bitset<W> comp[kMaxSegs];
    int nc = 0;
    Bitset<W> singles;
    Bitset<W> rest = P.andNot(first);
    if (first.isSingle()) singles |= first; else comp[nc++] = first;
    while (rest.any()) {
      Bitset<W> seen, fr;
      seen.set(rest.lsb());
      fr = seen;
      while (fr.any()) {
        const int v = fr.lsb(); fr.reset(v);
        const Bitset<W> nb = P.andNot(nonAdj[v]).andNot(seen);
        seen |= nb; fr |= nb;
      }
      rest.andNotEq(seen);
      if (seen.isSingle()) singles |= seen; else comp[nc++] = seen;
    }
    // An isolated candidate is in every maximum extension.
    const int base = curSize + singles.popcount();
    curSet |= singles;
    if (nc == 0) {
      if (base > out.best) out.reset(base);
      if (base == out.best) out.push(curSet);
      return;
    }
    if (nc == 1) {
      search<true>(out, comp[0], curSet, base, rowIds, rCnt, colIds, cCnt);
      return;
    }
    // Upper bound per component: queens <= min(row segments, column segments) it touches.
    int ub[kMaxSegs], sumUB = 0;
    for (int i = 0; i < nc; ++i) {
      int rs = 0, cs = 0;
      for (int j = 0; j < rCnt; ++j) rs += (comp[i] & rowSegMask[rowIds[j]]).any();
      for (int j = 0; j < cCnt; ++j) cs += (comp[i] & colSegMask[colIds[j]]).any();
      ub[i] = rs < cs ? rs : cs;
      sumUB += ub[i];
    }
    if (base + sumUB < out.best) return;
    // Smallest components first: they are cheap and tighten the bound for the rest.
    for (int i = 1; i < nc; ++i)
      for (int j = i; j > 0 && comp[j].popcount() < comp[j - 1].popcount(); --j) {
        std::swap(comp[j], comp[j - 1]); std::swap(ub[j], ub[j - 1]);
      }
    Prod<W> prod;
    prod.base = curSet;
    prod.factors.resize(nc);
    int got = base;
    for (int i = 0; i < nc; ++i) {
      sumUB -= ub[i];
      // Component i must reach needI queens, or this node cannot reach out.best.
      const int needI = out.best - got - sumUB;
      SolSet<W>& f = prod.factors[i];
      f.best = needI > 1 ? needI : 1;
      search<true>(f, comp[i], Bitset<W>{}, 0, rowIds, rCnt, colIds, cCnt);
      if (f.empty()) return;
      got += f.best;
    }
    if (got < out.best) return;
    if (got > out.best) out.reset(got);
    out.prods.push_back(std::move(prod));
  }

  template <bool Decomp>
  void search(SolSet<W>& out, Bitset<W> P, Bitset<W> curSet, int curSize,
              const uint8_t* parentRowIds, int parentRowCnt,
              const uint8_t* parentColIds, int parentColCnt) {
    uint8_t rowIds[kMaxSegs], rowSzs[kMaxSegs];
    uint8_t colIds[kMaxSegs], colSzs[kMaxSegs];
    const uint8_t* srcRow = parentRowIds;
    const uint8_t* srcCol = parentColIds;
    int srcRowCnt = parentRowCnt, srcColCnt = parentColCnt;
    int rCnt = 0, cCnt = 0, rowHist[13], colHist[13], need = 0;

    while (true) {
      if (P.none()) {
        if (curSize > out.best) { out.reset(curSize); out.push(curSet); }
        else if (curSize == out.best) out.push(curSet);
        return;
      }
      if (curSize >= out.best) out.reset(curSize + 1);
      need = out.best - curSize;
      const int pSize = P.popcount();
      if (pSize < need) return;
      if (pSize == 1) { curSet |= P; out.push(curSet); return; }

      for (int s = 1; s <= 12; ++s) rowHist[s] = 0;
      rCnt = 0;
      int rowMinSz = 1000;
      for (int i = 0; i < srcRowCnt; ++i) {
        const uint8_t id = srcRow[i];
        const Bitset<W> inter = P & rowSegMask[id];
        if (inter.any()) {
          const int sz = inter.popcount();
          rowIds[rCnt] = id; rowSzs[rCnt] = static_cast<uint8_t>(sz); ++rCnt; ++rowHist[sz];
          if (sz < rowMinSz) rowMinSz = sz;
        }
      }
      if (rCnt < need) return;
      if (rCnt == need && rowMinSz == 1) {
        for (int i = 0; i < rCnt; ++i) {
          if (rowSzs[i] == 1) {
            const Bitset<W> inter = P & rowSegMask[rowIds[i]];
            if (inter.none()) return;
            const int v = inter.lsb();
            curSet.set(v); ++curSize; P &= nonAdj[v];
          }
        }
        srcRow = rowIds; srcRowCnt = rCnt;
        continue;
      }

      for (int s = 1; s <= 12; ++s) colHist[s] = 0;
      cCnt = 0;
      int colMinSz = 1000;
      for (int i = 0; i < srcColCnt; ++i) {
        const uint8_t id = srcCol[i];
        const Bitset<W> inter = P & colSegMask[id];
        if (inter.any()) {
          const int sz = inter.popcount();
          colIds[cCnt] = id; colSzs[cCnt] = static_cast<uint8_t>(sz); ++cCnt; ++colHist[sz];
          if (sz < colMinSz) colMinSz = sz;
        }
      }
      if (cCnt < need) return;
      if (cCnt == need && colMinSz == 1) {
        for (int i = 0; i < cCnt; ++i) {
          if (colSzs[i] == 1) {
            const Bitset<W> inter = P & colSegMask[colIds[i]];
            if (inter.none()) return;
            const int v = inter.lsb();
            curSet.set(v); ++curSize; P &= nonAdj[v];
          }
        }
        srcRow = rowIds; srcRowCnt = rCnt;
        srcCol = colIds; srcColCnt = cCnt;
        continue;
      }

      if (need == 1) {
        auto emitAll = [&]() {
          Bitset<W> rem = P;
          while (rem.any()) {
            const int v = rem.lsb(); rem.reset(v);
            Bitset<W> sol = curSet; sol.set(v); out.push(sol);
          }
        };
        if (rCnt == 1 || cCnt == 1) { emitAll(); return; }
        bool hasPair = false;
        Bitset<W> scan = P;
        while (scan.any()) {
          const int v = scan.lsb(); scan.reset(v);
          if ((P & nonAdj[v]).any()) { hasPair = true; break; }
        }
        if (!hasPair) { emitAll(); return; }
        out.reset(curSize + 2);
        srcRow = rowIds; srcRowCnt = rCnt;
        srcCol = colIds; srcColCnt = cCnt;
        continue;
      }
      break;
    }

    // Dynamic decomposition: if the candidates P split into independent
    // components, solve each one on its own and keep the result as a product.
    if constexpr (Decomp) {
      Bitset<W> seen, fr;
      seen.set(P.lsb());
      fr = seen;
      while (fr.any()) {
        const int v = fr.lsb(); fr.reset(v);
        const Bitset<W> nb = P.andNot(nonAdj[v]).andNot(seen);
        seen |= nb; fr |= nb;
      }
      if (P.andNot(seen).any()) {
        decompose(out, P, seen, curSet, curSize, rowIds, rCnt, colIds, cCnt);
        return;
      }
    }

    int rowBranchSize = 0;
    { int ns = rCnt - need + 1; for (int s = 1; s <= 12 && ns > 0; ++s) { const int t = rowHist[s] < ns ? rowHist[s] : ns; rowBranchSize += t * s; ns -= t; } }
    int colBranchSize = 0;
    { int ns = cCnt - need + 1; for (int s = 1; s <= 12 && ns > 0; ++s) { const int t = colHist[s] < ns ? colHist[s] : ns; colBranchSize += t * s; ns -= t; } }
    const int segCap = rowBranchSize < colBranchSize ? rowBranchSize : colBranchSize;

    // Skip costly greedy coloring + Re-NUMBER whenever segment pigeonhole cover already has <= 3 branches.
    Bitset<W> U = P;
    int colorBranchSize = 10000;
    const int limit = need - 1;
    if (segCap > 3) {
      int numColors = 0;
      while (numColors < limit && U.any()) {
        Bitset<W> q = U, col;
        while (q.any()) {
          const int v = q.lsb();
          col.set(v); U.reset(v); q.reset(v); q.andNotEq(nonAdj[v]);
        }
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
                if (k2 == k1) continue;
                if ((colorScratch[k2] & nonAdj[w]).none()) {
                  colorScratch[k1].reset(w); colorScratch[k2].set(w); colorScratch[k1].set(v);
                  absorbed = true; break;
                }
              }
              if (absorbed) break;
            }
          }
          if (!absorbed) {
            nextU.set(v);
            if (++uc >= segCap) break;
          }
        }
        if (uc == 0) return;
        U = nextU;
        colorBranchSize = uc;
      }
    }

    auto childRecurse = [&](int v) {
      P.reset(v);
      const Bitset<W> nextP = P & nonAdj[v];
      if (curSize + 1 + nextP.popcount() < out.best) return;
      Bitset<W> nextCur = curSet;
      nextCur.set(v);
      search<Decomp>(out, nextP, nextCur, curSize + 1, rowIds, rCnt, colIds, cCnt);
    };

    if (colorBranchSize < segCap) {
      int remU = colorBranchSize;
      while (U.any()) {
        if (limit + remU < out.best - curSize) break;
        const int v = U.msb();
        U.reset(v); --remU;
        childRecurse(v);
      }
    } else if (rowBranchSize <= colBranchSize) {
      uint8_t chosen[kMaxSegs];
      const int needSegs = rCnt - need + 1;
      int taken = 0;
      for (int s = 1; s <= 12 && taken < needSegs; ++s) {
        if (!rowHist[s]) continue;
        for (int i = 0; i < rCnt && taken < needSegs; ++i)
          if (rowSzs[i] == s) chosen[taken++] = rowIds[i];
      }
      int remCliques = rCnt;
      for (int idx = 0; idx < taken; ++idx) {
        if (remCliques < out.best - curSize) break;
        Bitset<W> seg = P & rowSegMask[chosen[idx]];
        while (seg.any()) { const int v = seg.msb(); seg.reset(v); childRecurse(v); }
        --remCliques;
      }
    } else {
      uint8_t chosen[kMaxSegs];
      const int needSegs = cCnt - need + 1;
      int taken = 0;
      for (int s = 1; s <= 12 && taken < needSegs; ++s) {
        if (!colHist[s]) continue;
        for (int i = 0; i < cCnt && taken < needSegs; ++i)
          if (colSzs[i] == s) chosen[taken++] = colIds[i];
      }
      int remCliques = cCnt;
      for (int idx = 0; idx < taken; ++idx) {
        if (remCliques < out.best - curSize) break;
        Bitset<W> seg = P & colSegMask[chosen[idx]];
        while (seg.any()) { const int v = seg.msb(); seg.reset(v); childRecurse(v); }
        --remCliques;
      }
    }
  }

  __attribute__((noinline)) void buildCompGraph(
      const int* compVerts, int compSize, const uint8_t* globalPacked,
      const Bitset<3>* globalAdj, const uint8_t* globalRowSeg,
      const uint8_t* globalColSeg) {
    V = compSize;
    Bitset<W> rawAdj[kMaxCells];
    int globalToRaw[kMaxCells];
    for (int i = 0; i < kMaxCells; ++i) globalToRaw[i] = -1;
    for (int i = 0; i < V; ++i) globalToRaw[compVerts[i]] = i;

    for (int i = 0; i < V; ++i) {
      Bitset<3> ga = globalAdj[compVerts[i]];
      while (ga.any()) {
        const int g = ga.lsb(); ga.reset(g);
        const int r = globalToRaw[g];
        if (r >= 0) rawAdj[i].set(r);
      }
    }

    Bitset<W> active;
    for (int i = 0; i < V; ++i) active.set(i);
    int order[kMaxCells], rawToNew[kMaxCells];
    for (int pos = V - 1; pos >= 0; --pos) {
      int bestRaw = -1, maxConf = -1;
      Bitset<W> s = active;
      while (s.any()) {
        const int r = s.lsb(); s.reset(r);
        const int deg = (active & rawAdj[r]).popcount();
        if (deg > maxConf) { maxConf = deg; bestRaw = r; }
      }
      order[pos] = bestRaw;
      rawToNew[bestRaw] = pos;
      active.reset(bestRaw);
    }

    allVerts.clear();
    for (int i = 0; i < V; ++i) {
      allVerts.set(i);
      packedCoords[i] = globalPacked[compVerts[order[i]]];
    }

    for (int i = 0; i < V; ++i) {
      Bitset<W> adjMapped;
      Bitset<W> ra = rawAdj[order[i]];
      while (ra.any()) {
        const int r = ra.lsb(); ra.reset(r);
        adjMapped.set(rawToNew[r]);
      }
      nonAdj[i] = allVerts.andNot(adjMapped);
      nonAdj[i].reset(i);
    }

    int rowMap[kMaxCells], colMap[kMaxCells];
    for (int i = 0; i < kMaxCells; ++i) rowMap[i] = colMap[i] = -1;
    numRowSegs = numColSegs = 0;
    for (int i = 0; i < V; ++i) {
      const int g = compVerts[order[i]];
      const int rs = globalRowSeg[g];
      if (rowMap[rs] < 0) { rowMap[rs] = numRowSegs; rowSegMask[numRowSegs++].clear(); }
      rowSegMask[rowMap[rs]].set(i);

      const int cs = globalColSeg[g];
      if (colMap[cs] < 0) { colMap[cs] = numColSegs; colSegMask[numColSegs++].clear(); }
      colSegMask[colMap[cs]].set(i);
    }
  }

  void setup(const int* compVerts, int compSize,
             const uint8_t* globalPacked, const Bitset<3>* globalAdj,
             const uint8_t* globalRowSeg, const uint8_t* globalColSeg) {
    buildCompGraph(compVerts, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);

    // Sparse conflict graphs (dense walls) split often during search; only
    // then is the connectivity check worth its cost.
    int sumDeg = 0;
    for (int i = 0; i < V; ++i) sumDeg += V - 1 - nonAdj[i].popcount();
    const bool useDecomp = sumDeg <= 11 * V;
    root.inl = stackSols;
    root.inlCap = kStackSolCap;
    root.best = runHeuristics();

    uint8_t initRowIds[kMaxSegs], initColIds[kMaxSegs];
    for (int i = 0; i < numRowSegs; ++i) initRowIds[i] = static_cast<uint8_t>(i);
    for (int i = 0; i < numColSegs; ++i) initColIds[i] = static_cast<uint8_t>(i);
    if (useDecomp) search<true>(root, allVerts, Bitset<W>{}, 0, initRowIds, numRowSegs, initColIds, numColSegs);
    else search<false>(root, allVerts, Bitset<W>{}, 0, initRowIds, numRowSegs, initColIds, numColSegs);
  }

  void writeToArena(ArenaStore& arena) const {
    auto& meta = arena.comps[arena.compCount++];
    meta.optSize = static_cast<uint8_t>(root.best);
    meta.count = countSols(root);
    uint8_t* dst = arena.allocBlock(meta.count * static_cast<std::size_t>(root.best), meta);
    auto writeOne = [&](const Bitset<W>& sol) -> void {
      Bitset<W> s = sol;
      while (s.any()) {
        const int v = s.lsb(); s.reset(v);
        *dst++ = packedCoords[v];
      }
    };
    forEachSol(root, Bitset<W>{}, writeOne);
  }

  std::vector<std::vector<std::pair<int, int>>> emitDirect() const {
    const std::size_t cnt = countSols(root);
    std::vector<std::vector<std::pair<int, int>>> result;
    result.reserve(cnt);
    uint8_t pbuf[kMaxSegs];
    std::pair<int, int> cbuf[kMaxSegs];
    auto emitOne = [&](const Bitset<W>& sol) -> void {
      int len = 0;
      Bitset<W> s = sol;
      while (s.any()) { const int v = s.lsb(); s.reset(v); pbuf[len++] = packedCoords[v]; }
      
      for (int i = 0; i < len; ++i) cbuf[i] = {pbuf[i] >> 4, pbuf[i] & 0xFu};
      result.emplace_back(cbuf, cbuf + len);
    };
    forEachSol(root, Bitset<W>{}, emitOne);
    return result;
  }
};

template <int W>
__attribute__((noinline)) void solveCompToArena(
    const int* compVerts, int compSize, const uint8_t* globalPacked,
    const Bitset<3>* globalAdj, const uint8_t* globalRowSeg,
    const uint8_t* globalColSeg, ArenaStore& arena) {
  CompSolver<W> solver;
  solver.setup(compVerts, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);
  solver.writeToArena(arena);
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
    const ArenaStore& arena, uint8_t* forcedPacked, int forcedLen) {
  if (arena.compCount == 0) {
    std::pair<int, int> outCoords[kMaxCells];
    for (int i = 0; i < forcedLen; ++i) outCoords[i] = {forcedPacked[i] >> 4, forcedPacked[i] & 0xFu};
    std::vector<std::vector<std::pair<int, int>>> out;
    out.reserve(1);
    out.emplace_back(outCoords, outCoords + forcedLen);
    return out;
  }

  std::size_t totalSols = 1;
  int totalQueens = forcedLen;
  for (int i = 0; i < arena.compCount; ++i) {
    totalSols *= arena.comps[i].count;
    totalQueens += arena.comps[i].optSize;
  }

  std::vector<std::vector<std::pair<int, int>>> finalSolutions;
  finalSolutions.reserve(totalSols);

  uint8_t curPacked[kMaxCells];
  std::pair<int, int> outCoords[kMaxCells];
  for (int i = 0; i < forcedLen; ++i) curPacked[i] = forcedPacked[i];

  auto combine = [&](auto& self, int idx, int offset) -> void {
    if (idx == arena.compCount) {
      for (int i = 0; i < totalQueens; ++i) outCoords[i] = {curPacked[i] >> 4, curPacked[i] & 0xFu};
      finalSolutions.emplace_back(outCoords, outCoords + totalQueens);
      return;
    }
    const auto& meta = arena.comps[idx];
    const int k = meta.optSize;
    const uint8_t* ptr = arena.dataPtr(meta);
    for (std::size_t b = 0; b < meta.count; ++b, ptr += k) {
      for (int i = 0; i < k; ++i) curPacked[offset + i] = ptr[i];
      self(self, idx + 1, offset + k);
    }
  };

  combine(combine, 0, forcedLen);
  return finalSolutions;
}

__attribute__((noinline)) std::vector<std::vector<std::pair<int, int>>> solveWithWalls(
    int n, const uint8_t* globalPacked, int numCells, const uint8_t cellId[12][12]) {
  Bitset<3> globalAdj[kMaxCells];
  uint8_t globalRowSeg[kMaxCells];
  uint8_t globalColSeg[kMaxCells];

  auto linkSegment = [&](const int* ids, int cnt) {
    if (cnt <= 1) return;
    Bitset<3> segMask;
    for (int i = 0; i < cnt; ++i) segMask.set(ids[i]);
    for (int i = 0; i < cnt; ++i) {
      const int u = ids[i];
      globalAdj[u] |= segMask;
      globalAdj[u].reset(u);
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
        const int u = cellId[r][c++];
        globalRowSeg[u] = static_cast<uint8_t>(rowSegCount);
        segBuf[cnt++] = u;
      }
      linkSegment(segBuf, cnt);
      ++rowSegCount;
    }
  }

  int colSegCount = 0;
  for (int c = 0; c < n; ++c) {
    for (int r = 0; r < n; ) {
      while (r < n && cellId[r][c] == 0xFFu) ++r;
      if (r >= n) break;
      int cnt = 0;
      while (r < n && cellId[r][c] != 0xFFu) {
        const int u = cellId[r++][c];
        globalColSeg[u] = static_cast<uint8_t>(colSegCount);
        segBuf[cnt++] = u;
      }
      linkSegment(segBuf, cnt);
      ++colSegCount;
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
  ArenaStore arena;

  Bitset<3> unvisited;
  for (int i = 0; i < numCells; ++i) unvisited.set(i);

  int queue[kMaxCells];
  while (unvisited.any()) {
    const int start = unvisited.lsb();
    unvisited.reset(start);
    if (globalAdj[start].none()) {
      forcedPacked[forcedLen++] = globalPacked[start];
      continue;
    }

    int qHead = 0, qTail = 0;
    queue[qTail++] = start;
    while (qHead < qTail) {
      const int u = queue[qHead++];
      Bitset<3> nbrs = globalAdj[u] & unvisited;
      while (nbrs.any()) {
        const int v = nbrs.lsb(); nbrs.reset(v);
        unvisited.reset(v);
        queue[qTail++] = v;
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
      uint8_t* dst = arena.allocBlock(static_cast<std::size_t>(compSize), meta);
      for (int i = 0; i < compSize; ++i) dst[i] = globalPacked[queue[i]];
      continue;
    }

    if (forcedLen == 0 && arena.compCount == 0 && unvisited.none()) {
      if (compSize <= 64) return solveSingleCompDirect<1>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);
      if (compSize <= 128) return solveSingleCompDirect<2>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);
      return solveSingleCompDirect<3>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg);
    }

    if (compSize <= 64) solveCompToArena<1>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg, arena);
    else if (compSize <= 128) solveCompToArena<2>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg, arena);
    else solveCompToArena<3>(queue, compSize, globalPacked, globalAdj, globalRowSeg, globalColSeg, arena);
  }

  return materializeArena(arena, forcedPacked, forcedLen);
}

}  // namespace

std::vector<std::vector<std::pair<int, int>>> solveWalled(
    int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > 12 || static_cast<int>(grid.size()) < n) return {};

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


