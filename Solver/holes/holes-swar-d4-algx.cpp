// Memory-Lightest Holes N-Queens solver (N <= 12):
// Zero-Array 2-Pass Shift-Bitmask D4-Orbit Search (sparse) + Register-Only SWAR AlgX (general).
// Every hot helper using reference params (placeReg/setLane) is force-inlined so WASM recursion
// frames spill 0 bytes to the linear-memory shadow stack (~0.06 KB max stack HWM, 0 B aux heap,
// 0 B mutable static, compact .wasm, pure ISO C++17 with hardware ctz/popcnt lowering).
#if __cplusplus >= 202002L
#include <bit>
#endif
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "nqueens.h"

namespace {

constexpr int kMaxN = 12;
constexpr uint64_t kOnes = 0x0001000100010001ULL;
constexpr uint64_t k7FFF = 0x7FFF7FFF7FFF7FFFULL;
constexpr uint64_t kHigh = 0x8000800080008000ULL;
constexpr uint64_t kData = 0x0FFF0FFF0FFF0FFFULL;
constexpr uint64_t kSentWord = 0x7000700070007000ULL;
constexpr uint64_t kColPack = 0x0001000200040008ULL;
constexpr uint64_t kDiagMain = 0x0008000400020001ULL;
constexpr uint64_t kDiagAnti = 0x0001000200040008ULL;

// Keep without always_inline so LLVM LoopIdiomRecognize lowers these to hardware i32/i64 ctz/popcnt.
inline int popcnt32(uint32_t x) {
#if __cplusplus >= 202002L
  return std::popcount(x);
#else
  int c = 0;
  while (x) {
    x &= x - 1u;
    ++c;
  }
  return c;
#endif
}

inline int popcnt64(uint64_t x) {
#if __cplusplus >= 202002L
  return std::popcount(x);
#else
  int c = 0;
  while (x) {
    x &= x - 1ULL;
    ++c;
  }
  return c;
#endif
}

inline int ctzBit32(uint32_t b) {
#if __cplusplus >= 202002L
  return std::countr_zero(b);
#else
  return popcnt32((b & (~b + 1u)) - 1u);
#endif
}

inline int ctz64(uint64_t x) {
#if __cplusplus >= 202002L
  return std::countr_zero(x);
#else
  return popcnt64((x & (~x + 1ULL)) - 1ULL);
#endif
}

__attribute__((always_inline)) inline int centerDist(int i, int m) {
  const int d = 2 * i - m;
  return d < 0 ? -d : d;
}

__attribute__((always_inline)) inline uint32_t getLane(int r, uint64_t d0, uint64_t d1,
                                                       uint64_t d2) {
  const uint64_t w = (r < 4) ? d0 : (r < 8 ? d1 : d2);
  return static_cast<uint32_t>((w >> ((r & 3) << 4)) & 0xFFFu);
}

__attribute__((always_inline)) inline void setLane(int r, uint32_t mask, uint64_t& d0, uint64_t& d1,
                                                   uint64_t& d2) {
  const int sh = (r & 3) << 4;
  const uint64_t clr = ~(0xFFFFULL << sh);
  const uint64_t val = static_cast<uint64_t>(mask) << sh;
  if (r < 4) d0 = (d0 & clr) | val;
  else if (r < 8) d1 = (d1 & clr) | val;
  else d2 = (d2 & clr) | val;
}

__attribute__((always_inline)) inline uint64_t killWord(int base, int r, int c, uint64_t colMask4) {
  const int dm = base + c - r;
  const uint64_t mVal = (dm >= 0) ? (kDiagMain << (dm & 15)) : (kDiagMain >> ((-dm) & 15));
  const uint64_t mBits = (static_cast<uint32_t>(dm + 3) <= 14u) ? (mVal & kData) : 0ULL;
  const int da = r + c - base;
  const uint64_t aVal = (da >= 3) ? (kDiagAnti << ((da - 3) & 15)) : (kDiagAnti >> ((3 - da) & 15));
  const uint64_t aBits = (static_cast<uint32_t>(da) <= 14u) ? (aVal & kData) : 0ULL;
  return colMask4 | mBits | aBits;
}

__attribute__((always_inline)) inline void placeReg(int r, int c, uint64_t& d0, uint64_t& d1,
                                                    uint64_t& d2) {
  const uint64_t colMask4 = (1ULL << c) * kOnes;
  d0 &= ~killWord(0, r, c, colMask4);
  d1 &= ~killWord(4, r, c, colMask4);
  d2 &= ~killWord(8, r, c, colMask4);
  const int sh = (r & 3) << 4;
  const uint64_t clr = ~(0xFFFFULL << sh);
  const uint64_t snt = 0x7000ULL << sh;
  if (r < 4) d0 = (d0 & clr) | snt;
  else if (r < 8) d1 = (d1 & clr) | snt;
  else d2 = (d2 & clr) | snt;
}

__attribute__((always_inline)) inline uint32_t cellOpen(int r, int c, uint64_t a0, uint64_t a1,
                                                        uint64_t a2) {
  const uint64_t w = (r < 4) ? a0 : (r < 8 ? a1 : a2);
  return static_cast<uint32_t>((w >> (((r & 3) << 4) + c)) & 1ULL);
}

__attribute__((noinline)) void emitSnapshotCold(const std::vector<int>& board, size_t idx) {
  char buf[32];
  buf[0] = 's';
  buf[1] = 'o';
  buf[2] = 'l';
  buf[3] = 'u';
  buf[4] = 't';
  buf[5] = 'i';
  buf[6] = 'o';
  buf[7] = 'n';
  buf[8] = ' ';
  char rev[20];
  int k = 0;
  size_t v = idx;
  do {
    rev[k++] = static_cast<char>('0' + (v % 10u));
    v /= 10u;
  } while (v);
  int p = 9;
  while (k > 0) buf[p++] = rev[--k];
  buf[p] = '\0';
  snapshot(nq::queensOf(board), buf);
}

__attribute__((noinline)) void emitPackedDirect(uint64_t packed, int n, bool debug,
                                                std::vector<std::vector<int>>& out) {
  out.emplace_back(n);
  int* dst = out.back().data();
  uint64_t p = packed;
  for (int r = 0; r < n; ++r) {
    dst[r] = static_cast<int>(p & 0xFu);
    p >>= 4;
  }
  if (debug) emitSnapshotCold(out.back(), out.size());
}

__attribute__((noinline)) void emitD4Direct(uint64_t packed, uint32_t mask, int n, bool debug,
                                            std::vector<std::vector<int>>& out) {
  const int m = n - 1;
  if (!debug && mask == 0xFFu) {
    const size_t base = out.size();
    for (int k = 0; k < 8; ++k) out.emplace_back(n);
    int* a0 = out[base + 0].data();
    int* a1 = out[base + 1].data();
    int* a2 = out[base + 2].data();
    int* a3 = out[base + 3].data();
    int* a4 = out[base + 4].data();
    int* a5 = out[base + 5].data();
    int* a6 = out[base + 6].data();
    int* a7 = out[base + 7].data();
    uint64_t p = packed;
    for (int r = 0; r < n; ++r) {
      const int c = static_cast<int>(p & 0xFu);
      p >>= 4;
      const int mr = m - r;
      const int mc = m - c;
      a0[r] = c;
      a1[r] = mc;
      a2[mr] = c;
      a3[mr] = mc;
      a4[c] = r;
      a5[c] = mr;
      a6[mc] = r;
      a7[mc] = mr;
    }
    return;
  }
  uint32_t km = mask;
  while (km) {
    const uint32_t kb = km & (~km + 1u);
    km ^= kb;
    const int k = ctzBit32(kb);
    out.emplace_back(n);
    int* dst = out.back().data();
    uint64_t p = packed;
    if (k < 4) {
      for (int r = 0; r < n; ++r) {
        const int c = static_cast<int>(p & 0xFu);
        p >>= 4;
        dst[(k & 2) ? (m - r) : r] = (k & 1) ? (m - c) : c;
      }
    } else {
      for (int r = 0; r < n; ++r) {
        const int c = static_cast<int>(p & 0xFu);
        p >>= 4;
        dst[(k & 2) ? (m - c) : c] = (k & 1) ? (m - r) : r;
      }
    }
    if (debug) emitSnapshotCold(out.back(), out.size());
  }
}

uint64_t augmentReg(int r, uint64_t state, uint64_t a0, uint64_t a1, uint64_t a2) {
  const uint32_t visited = static_cast<uint32_t>((state >> 48) & 0xFFFu);
  uint32_t cand = getLane(r, a0, a1, a2) & ~visited;
  while (cand) {
    const uint32_t b = cand & (~cand + 1u);
    cand ^= b;
    const int c = ctzBit32(b);
    state |= static_cast<uint64_t>(b) << 48;
    const int owner = static_cast<int>((state >> (c << 2)) & 0xFu);
    if (owner == 15) {
      const uint64_t clr = ~(0xFULL << (c << 2));
      return (state & clr) | (static_cast<uint64_t>(r) << (c << 2)) | (1ULL << 63);
    }
    const uint64_t next = augmentReg(owner, state, a0, a1, a2);
    if (next >> 63) {
      const uint64_t clr = ~(0xFULL << (c << 2));
      return (next & clr) | (static_cast<uint64_t>(r) << (c << 2));
    }
    state = next;
  }
  return state & ~(1ULL << 63);
}

__attribute__((noinline)) bool hasPerfectMatchingReg(uint32_t freeRows, uint64_t a0, uint64_t a1,
                                                     uint64_t a2) {
  uint64_t owner = 0x0000FFFFFFFFFFFFULL;
  uint32_t fr = freeRows;
  while (fr) {
    const uint32_t rb = fr & (~fr + 1u);
    fr ^= rb;
    const int r = ctzBit32(rb);
    const uint64_t res = augmentReg(r, owner, a0, a1, a2);
    if ((res >> 63) == 0ULL) return false;
    owner = res & 0x0000FFFFFFFFFFFFULL;
  }
  return true;
}

__attribute__((noinline)) uint32_t canonMaskCornerReg(uint64_t packed, int n) {
  uint64_t inv = 0;
  uint64_t p = packed;
  for (int r = 0; r < n; ++r) {
    const int c = static_cast<int>(p & 0xFu);
    p >>= 4;
    inv |= static_cast<uint64_t>(r) << (c << 2);
  }
  for (int r = 2; r < n; ++r) {
    const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
    const int ir = static_cast<int>((inv >> (r << 2)) & 0xFu);
    if (ir != qr) return (ir < qr) ? 0u : 0xFFu;
  }
  return 0x69u;
}

__attribute__((noinline)) uint32_t canonMaskInteriorReg(uint64_t packed, int n, int curK,
                                                        int qK, int qMK, int qM) {
  const int m = n - 1;
  const int mk = m - curK;
  const bool t180 = (qM == mk);
  const bool tR90 = (qMK == 0);
  const bool tR270 = (qK == m);
  bool sym180 = false;
  bool sym90 = false;
  if (t180) {
    int cmp = 0;
    for (int r = 1; r <= m; ++r) {
      const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
      const int t = m - static_cast<int>((packed >> ((m - r) << 2)) & 0xFu);
      if (t != qr) {
        cmp = (t < qr) ? -1 : 1;
        break;
      }
    }
    if (cmp < 0) return 0u;
    sym180 = (cmp == 0);
  }
  if (tR90 | tR270) {
    uint64_t inv = 0;
    uint64_t p = packed;
    for (int r = 0; r < n; ++r) {
      const int c = static_cast<int>(p & 0xFu);
      p >>= 4;
      inv |= static_cast<uint64_t>(r) << (c << 2);
    }
    if (tR90) {
      int cmp = 0;
      for (int r = 1; r <= m; ++r) {
        const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
        const int t = m - static_cast<int>((inv >> (r << 2)) & 0xFu);
        if (t != qr) {
          cmp = (t < qr) ? -1 : 1;
          break;
        }
      }
      if (cmp < 0) return 0u;
      if (cmp == 0) sym90 = true;
    }
    if (tR270) {
      int cmp = 0;
      for (int r = 1; r <= m; ++r) {
        const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
        const int t = static_cast<int>((inv >> ((m - r) << 2)) & 0xFu);
        if (t != qr) {
          cmp = (t < qr) ? -1 : 1;
          break;
        }
      }
      if (cmp < 0) return 0u;
      if (cmp == 0) sym90 = true;
    }
  }
  return sym90 ? 0x03u : (sym180 ? 0x33u : 0xFFu);
}

inline uint32_t aliveMaskReg(uint64_t packed, int n, uint64_t a0, uint64_t a1, uint64_t a2) {
  const int m = n - 1;
  uint32_t alive = 0xFFu;
  uint64_t p = packed;
  for (int r = 0; r < n; ++r) {
    const int c = static_cast<int>(p & 0xFu);
    p >>= 4;
    const int mr = m - r;
    const int mc = m - c;
    const uint32_t ok = cellOpen(r, c, a0, a1, a2) | (cellOpen(r, mc, a0, a1, a2) << 1) |
                        (cellOpen(mr, c, a0, a1, a2) << 2) | (cellOpen(mr, mc, a0, a1, a2) << 3) |
                        (cellOpen(c, r, a0, a1, a2) << 4) | (cellOpen(c, mr, a0, a1, a2) << 5) |
                        (cellOpen(mc, r, a0, a1, a2) << 6) | (cellOpen(mc, mr, a0, a1, a2) << 7);
    alive &= ok;
    if (!alive) return 0u;
  }
  return alive;
}

inline uint32_t cellAliveMask(int r, int c, int m, uint64_t a0, uint64_t a1, uint64_t a2) {
  const int mr = m - r;
  const int mc = m - c;
  return cellOpen(r, c, a0, a1, a2) | (cellOpen(r, mc, a0, a1, a2) << 1) |
         (cellOpen(mr, c, a0, a1, a2) << 2) | (cellOpen(mr, mc, a0, a1, a2) << 3) |
         (cellOpen(c, r, a0, a1, a2) << 4) | (cellOpen(c, mr, a0, a1, a2) << 5) |
         (cellOpen(mc, r, a0, a1, a2) << 6) | (cellOpen(mc, mr, a0, a1, a2) << 7);
}

// ---- Sparse Path: Compact Zero-Array Shift-Bitmask D4-Orbit Search ----

struct ShiftD4Ctx {
  int n = 0;
  int m = 0;
  int curK = 0;
  int c1 = 0;
  uint32_t full = 0;
  uint32_t noSides = 0;
  uint32_t botMask = 0;
  uint64_t allow0 = 0;
  uint64_t allow1 = 0;
  uint64_t allow2 = 0;
  size_t total = 0;
  std::vector<std::vector<int>>* out = nullptr;
  bool debug = false;

  template <bool HasHoles, bool CountOnly, bool Corner>
  __attribute__((always_inline)) inline void finishLeaf(uint64_t packed, int qM) {
    uint32_t alive = 0xFFu;
    if constexpr (HasHoles) {
      alive = aliveMaskReg(packed, n, allow0, allow1, allow2);
      if (!alive) return;
    }
    uint32_t mask = alive;
    if constexpr (Corner) {
      if (static_cast<int>((packed >> (c1 << 2)) & 0xFu) == 1) {
        mask = alive & canonMaskCornerReg(packed, n);
        if (!mask) return;
      }
    } else {
      const int k = curK;
      const int mk = m - k;
      const int qK = static_cast<int>((packed >> (k << 2)) & 0xFu);
      const int qMK = static_cast<int>((packed >> (mk << 2)) & 0xFu);
      if ((qM == mk) | (qMK == 0) | (qK == m)) {
        mask = alive & canonMaskInteriorReg(packed, n, k, qK, qMK, qM);
        if (!mask) return;
      }
    }
    if constexpr (CountOnly) {
      total += static_cast<size_t>(popcnt32(mask));
    } else {
      emitD4Direct(packed, mask, n, debug, *out);
    }
  }

  template <bool HasHoles, bool CountOnly, bool Corner>
  void dfs(int r, uint32_t cols, uint32_t ld, uint32_t rd, uint64_t packed) {
    if (r == m - 1) {
      uint32_t allow = full;
      if constexpr (Corner) {
        if (r < c1) allow = full & ~2u;
      } else {
        if (r < curK || r >= n - curK) allow = noSides;
      }
      uint32_t av = allow & ~(cols | ld | rd);
      while (av) {
        const uint32_t b = av & (~av + 1u);
        av ^= b;
        const uint32_t avM = botMask & ~((cols | b) | ((ld | b) << 1) | ((rd | b) >> 1));
        if (avM) {
          const int cPrev = ctzBit32(b);
          const int cM = ctzBit32(avM);
          const uint64_t p = packed | (static_cast<uint64_t>(cPrev) << (r << 2)) |
                             (static_cast<uint64_t>(cM) << (m << 2));
          finishLeaf<HasHoles, CountOnly, Corner>(p, cM);
        }
      }
      return;
    }

    uint32_t allow = full;
    if constexpr (Corner) {
      if (r < c1) allow = full & ~2u;
    } else {
      if (r < curK || r >= n - curK) allow = noSides;
    }
    uint32_t av = allow & ~(cols | ld | rd);
    while (av) {
      const uint32_t b = av & (~av + 1u);
      av ^= b;
      const int c = ctzBit32(b);
      dfs<HasHoles, CountOnly, Corner>(r + 1, cols | b, (ld | b) << 1, (rd | b) >> 1,
                                       packed | (static_cast<uint64_t>(c) << (r << 2)));
    }
  }

  template <bool HasHoles, bool CountOnly>
  void runAll() {
    // Family 1: Corner queen (0, 0).
    curK = 0;
    const uint32_t c00Al = HasHoles ? cellAliveMask(0, 0, m, allow0, allow1, allow2) : 0xFFu;
    if (c00Al) {
      for (int cc1 = 2; cc1 <= n - 2; ++cc1) {
        const bool last = (n > 4 && cc1 == n - 2);
        if constexpr (HasHoles) {
          uint32_t al = c00Al & cellAliveMask(1, cc1, m, allow0, allow1, allow2);
          if (last) al &= cellAliveMask(m, 1, m, allow0, allow1, allow2);
          if (!al) continue;
        }
        c1 = cc1;
        botMask = last ? 2u : full;
        const uint32_t cols = 1u | (1u << cc1);
        const uint32_t ld = (1u << 2) | (1u << (cc1 + 1));
        const uint32_t rd = 1u << (cc1 - 1);
        dfs<HasHoles, CountOnly, true>(2, cols, ld, rd, static_cast<uint64_t>(cc1) << 4);
      }
    }

    // Family 2a: Nearest border queen (0, 1).
    curK = 1;
    const uint32_t c01Al = HasHoles ? cellAliveMask(0, 1, m, allow0, allow1, allow2) : 0xFFu;
    if (c01Al) {
      for (int cc1 = 3; cc1 <= m; ++cc1) {
        if constexpr (HasHoles) {
          if ((c01Al & cellAliveMask(1, cc1, m, allow0, allow1, allow2)) == 0u) continue;
        }
        botMask = (cc1 == m) ? (1u << (m - 1)) : noSides;
        const uint32_t cols = 2u | (1u << cc1);
        const uint32_t ld = (1u << 3) | (1u << (cc1 + 1));
        const uint32_t rd = 1u << (cc1 - 1);
        dfs<HasHoles, CountOnly, false>(2, cols, ld, rd,
                                        1ULL | (static_cast<uint64_t>(cc1) << 4));
      }
    }

    // Family 2b: Nearest border queen (0, c0), 2 <= c0 <= (n - 2) / 2.
    for (int c0 = 2; c0 <= (n - 2) / 2; ++c0) {
      if constexpr (HasHoles) {
        if (cellAliveMask(0, c0, m, allow0, allow1, allow2) == 0u) continue;
      }
      curK = c0;
      botMask = ((1u << (n - 2 * c0)) - 1u) << c0;
      dfs<HasHoles, CountOnly, false>(1, 1u << c0, 1u << (c0 + 1), 1u << (c0 - 1),
                                      static_cast<uint64_t>(c0));
    }
  }
};

// ---- General Path: Zero-Array Register-Only SWAR AlgX (always_inline placeReg -> 0 B spill) ----

struct GenSwarCtx {
  int n = 0;
  int m = 0;
  uint32_t full = 0;
  uint32_t centralCols = 0;
  size_t total = 0;
  std::vector<std::vector<int>>* out = nullptr;
  bool debug = false;

  template <bool CountOnly>
  __attribute__((always_inline)) inline void onLeaf(uint64_t packed) {
    if constexpr (CountOnly) {
      ++total;
    } else {
      emitPackedDirect(packed, n, debug, *out);
    }
  }

  template <bool CountOnly>
  void dfs(int rem, uint32_t rowMask, uint32_t colMask, uint64_t d0, uint64_t d1, uint64_t d2,
           uint64_t packed) {
    for (;;) {
      if ((~(d0 + k7FFF) | ~(d1 + k7FFF) | ~(d2 + k7FFF)) & kHigh) return;

      if (rem == 2) {
        const uint32_t fr = full ^ rowMask;
        const uint32_t rb0 = fr & (~fr + 1u);
        const int r0 = ctzBit32(rb0);
        const int r1 = ctzBit32(fr ^ rb0);
        const uint32_t fc = full ^ colMask;
        const uint32_t cb0 = fc & (~fc + 1u);
        const uint32_t cb1 = fc ^ cb0;
        const int c0 = ctzBit32(cb0);
        const int c1 = ctzBit32(cb1);
        if (r1 - r0 != c1 - c0) {
          const uint32_t av0 = getLane(r0, d0, d1, d2);
          const uint32_t av1 = getLane(r1, d0, d1, d2);
          if ((av0 & cb0) && (av1 & cb1)) {
            onLeaf<CountOnly>(packed | (static_cast<uint64_t>(c0) << (r0 << 2)) |
                              (static_cast<uint64_t>(c1) << (r1 << 2)));
          }
          if ((av0 & cb1) && (av1 & cb0)) {
            onLeaf<CountOnly>(packed | (static_cast<uint64_t>(c1) << (r0 << 2)) |
                              (static_cast<uint64_t>(c0) << (r1 << 2)));
          }
        }
        return;
      }

      const uint64_t y0 = d0 & (d0 - kOnes);
      const uint64_t y1 = d1 & (d1 - kOnes);
      const uint64_t y2 = d2 & (d2 - kOnes);
      const uint64_t o0 = ~(y0 + k7FFF) & kHigh;
      const uint64_t o1 = ~(y1 + k7FFF) & kHigh;
      const uint64_t o2 = ~(y2 + k7FFF) & kHigh;
      if (o0 | o1 | o2) {
        const uint64_t ow = o1 ? o1 : (o0 ? o0 : o2);
        const uint64_t dw = o1 ? d1 : (o0 ? d0 : d2);
        const int l = ctz64(ow) >> 4;
        const int r = (o1 ? 4 : (o0 ? 0 : 8)) + l;
        const uint32_t cb = static_cast<uint32_t>((dw >> (l << 4)) & 0xFFFu);
        const int c = ctzBit32(cb);
        --rem;
        rowMask |= (1u << r);
        colMask |= cb;
        placeReg(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }

      const uint64_t o01 = d0 | d1;
      const uint64_t t01 = d0 & d1;
      const uint64_t once4 = o01 | d2;
      const uint64_t twice4 = t01 | (o01 & d2);
      const uint32_t oA = static_cast<uint32_t>(once4);
      const uint32_t oB = static_cast<uint32_t>(once4 >> 32);
      const uint32_t tA = static_cast<uint32_t>(twice4);
      const uint32_t tB = static_cast<uint32_t>(twice4 >> 32);
      const uint32_t once2 = oA | oB;
      const uint32_t twice2 = tA | tB | (oA & oB);
      const uint32_t onceLo = once2 & 0xFFFu;
      const uint32_t onceHi = (once2 >> 16) & 0xFFFu;
      const uint32_t once = onceLo | onceHi;
      if ((once | colMask) != full) return;

      const uint32_t twiceLo = twice2 & 0xFFFu;
      const uint32_t twiceHi = (twice2 >> 16) & 0xFFFu;
      const uint32_t twice = twiceLo | twiceHi | (onceLo & onceHi);
      if (const uint32_t uniqueCols = once & ~twice) {
        const uint32_t cb = uniqueCols & (~uniqueCols + 1u);
        const int c = ctzBit32(cb);
        const uint64_t cm = static_cast<uint64_t>(cb) * kOnes;
        const uint64_t w1 = d1 & cm;
        const uint64_t w0 = d0 & cm;
        const uint64_t w = w1 ? w1 : (w0 ? w0 : (d2 & cm));
        const int r = (w1 ? 4 : (w0 ? 0 : 8)) + (ctz64(w) >> 4);
        --rem;
        rowMask |= (1u << r);
        colMask |= cb;
        placeReg(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }

      auto branchRow = [&](int r, uint32_t av) __attribute__((always_inline)) {
        const uint32_t cb0 = av & (~av + 1u);
        const uint32_t cb1 = av ^ cb0;
        const int c0 = ctzBit32(cb0);
        const int c1 = ctzBit32(cb1);
        const uint32_t nRM = rowMask | (1u << r);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        placeReg(r, c0, nd0, nd1, nd2);
        dfs<CountOnly>(rem - 1, nRM, colMask | cb0, nd0, nd1, nd2,
                       packed | (static_cast<uint64_t>(c0) << (r << 2)));
        --rem;
        rowMask = nRM;
        colMask |= cb1;
        placeReg(r, c1, d0, d1, d2);
        packed |= static_cast<uint64_t>(c1) << (r << 2);
      };

      auto branchColMask = [&](uint32_t cm) __attribute__((always_inline)) {
        int bestC;
        if ((cm & (cm - 1u)) == 0u) {
          bestC = ctzBit32(cm);
        } else {
          bestC = -1;
          int bestD = 99;
          while (cm) {
            const uint32_t cb = cm & (~cm + 1u);
            cm ^= cb;
            const int c = ctzBit32(cb);
            const int d = centerDist(c, m);
            if (d < bestD) {
              bestD = d;
              bestC = c;
            }
          }
        }
        const uint32_t cb = 1u << bestC;
        const uint32_t nCM = colMask | cb;
        const uint64_t v = ((d0 >> bestC) & kOnes) | (((d1 >> bestC) & kOnes) << 4) |
                           (((d2 >> bestC) & kOnes) << 8);
        const uint32_t rmask = static_cast<uint32_t>((v * kColPack) >> 48);
        const uint32_t rb0 = rmask & (~rmask + 1u);
        const uint32_t rb1 = rmask ^ rb0;
        const int r0 = ctzBit32(rb0);
        const int r1 = ctzBit32(rb1);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        placeReg(r0, bestC, nd0, nd1, nd2);
        dfs<CountOnly>(rem - 1, rowMask | rb0, nCM, nd0, nd1, nd2,
                       packed | (static_cast<uint64_t>(bestC) << (r0 << 2)));
        --rem;
        rowMask |= rb1;
        colMask = nCM;
        placeReg(r1, bestC, d0, d1, d2);
        packed |= static_cast<uint64_t>(bestC) << (r1 << 2);
      };

      if (const uint64_t tw1 = ~((y1 & (y1 - kOnes)) + k7FFF) & kHigh) {
        const uint32_t hi = static_cast<uint32_t>(tw1 >> 32);
        const uint32_t lo = static_cast<uint32_t>(tw1);
        const int r = (hi & 0x8000u) ? 6 : (static_cast<int32_t>(lo) < 0) ? 5
                      : (static_cast<int32_t>(hi) < 0) ? 7 : 4;
        branchRow(r, static_cast<uint32_t>((d1 >> ((r & 3) << 4)) & 0xFFFu));
        continue;
      }

      const uint64_t thrice4 = t01 & d2;
      const uint32_t hA = static_cast<uint32_t>(thrice4);
      const uint32_t hB = static_cast<uint32_t>(thrice4 >> 32);
      const uint32_t thrice2 = (hA | hB) | (tA & oB) | (oA & tB);
      const uint32_t thrice = (thrice2 & 0xFFFu) | ((thrice2 >> 16) & 0xFFFu) |
                              (twiceLo & onceHi) | (onceLo & twiceHi);
      const uint32_t c2 = twice & ~thrice;
      if (const uint32_t c2Cent = c2 & centralCols) {
        branchColMask(c2Cent);
        continue;
      }

      const uint64_t tw0 = ~((y0 & (y0 - kOnes)) + k7FFF) & kHigh;
      const uint64_t tw2 = ~((y2 & (y2 - kOnes)) + k7FFF) & kHigh;
      if (tw0 | tw2) {
        int r;
        if (tw0) {
          const uint32_t hi = static_cast<uint32_t>(tw0 >> 32);
          const uint32_t lo = static_cast<uint32_t>(tw0);
          r = (static_cast<int32_t>(hi) < 0) ? 3 : (hi & 0x8000u) ? 2
              : (static_cast<int32_t>(lo) < 0) ? 1 : 0;
        } else {
          const uint32_t hi = static_cast<uint32_t>(tw2 >> 32);
          const uint32_t lo = static_cast<uint32_t>(tw2);
          r = (lo & 0x8000u) ? 8 : (static_cast<int32_t>(lo) < 0) ? 9
              : (hi & 0x8000u) ? 10 : 11;
        }
        branchRow(r, static_cast<uint32_t>(((tw0 ? d0 : d2) >> ((r & 3) << 4)) & 0xFFFu));
        continue;
      }

      if (c2) {
        branchColMask(c2);
        continue;
      }

      int bestR = -1;
      int bestKey = 1000;
      uint32_t bestAv = 0;
      uint32_t fr = full ^ rowMask;
      while (fr) {
        const uint32_t rb = fr & (~fr + 1u);
        fr ^= rb;
        const int r = ctzBit32(rb);
        const uint32_t av = getLane(r, d0, d1, d2);
        const int key = (popcnt32(av) << 4) | centerDist(r, m);
        if (key < bestKey) {
          bestKey = key;
          bestR = r;
          bestAv = av;
        }
      }

      const uint32_t nRM = rowMask | (1u << bestR);
      uint32_t av = bestAv;
      while (av) {
        const uint32_t cb = av & (~av + 1u);
        av ^= cb;
        const int c = ctzBit32(cb);
        if (!av) {
          --rem;
          rowMask = nRM;
          colMask |= cb;
          placeReg(bestR, c, d0, d1, d2);
          packed |= static_cast<uint64_t>(c) << (bestR << 2);
          break;
        }
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        placeReg(bestR, c, nd0, nd1, nd2);
        dfs<CountOnly>(rem - 1, nRM, colMask | cb, nd0, nd1, nd2,
                       packed | (static_cast<uint64_t>(c) << (bestR << 2)));
      }
    }
  }
};

__attribute__((noinline)) std::vector<std::vector<int>> solveSparseD4(int n, int holeCount,
                                                                      uint64_t a0, uint64_t a1,
                                                                      uint64_t a2) {
  ShiftD4Ctx ctx;
  ctx.n = n;
  ctx.m = n - 1;
  ctx.full = (1u << n) - 1u;
  ctx.noSides = ctx.full & ~(1u | (1u << (n - 1)));
  ctx.allow0 = a0;
  ctx.allow1 = a1;
  ctx.allow2 = a2;
  if (holeCount == 0) ctx.runAll<false, true>();
  else ctx.runAll<true, true>();
  if (ctx.total == 0) return {};
  std::vector<std::vector<int>> solutions;
  solutions.reserve(ctx.total);
  ctx.out = &solutions;
  ctx.debug = snapshotsEnabled();
  if (holeCount == 0) ctx.runAll<false, false>();
  else ctx.runAll<true, false>();
  return solutions;
}

__attribute__((noinline)) std::vector<std::vector<int>> solveGeneralSwar(
    int n, int rem, uint32_t full, uint32_t rowMask, uint32_t colMask, uint64_t d0, uint64_t d1,
    uint64_t d2, uint64_t packed) {
  GenSwarCtx ctx;
  ctx.n = n;
  ctx.m = n - 1;
  ctx.full = full;
  uint32_t cc = 0;
  for (int i = 0; i < n; ++i) {
    if (centerDist(i, n - 1) <= 3) cc |= (1u << i);
  }
  ctx.centralCols = cc;
  ctx.dfs<true>(rem, rowMask, colMask, d0, d1, d2, packed);
  if (ctx.total == 0) return {};
  std::vector<std::vector<int>> solutions;
  solutions.reserve(ctx.total);
  ctx.out = &solutions;
  ctx.debug = snapshotsEnabled();
  ctx.dfs<false>(rem, rowMask, colMask, d0, d1, d2, packed);
  return solutions;
}

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > kMaxN || static_cast<int>(grid.size()) != n) return {};
  for (const auto& line : grid) {
    if (static_cast<int>(line.size()) != n) return {};
  }

  uint64_t a0 = kSentWord, a1 = kSentWord, a2 = kSentWord;
  int holeCount = 0;
  int minLineFree = n;
  for (int r = 0; r < n; ++r) {
    const std::string& line = grid[r];
    uint32_t mask = 0;
    for (int c = 0; c < n; ++c) {
      if (line[c] == 'H') ++holeCount;
      else mask |= (1u << c);
    }
    if (mask == 0) return {};
    setLane(r, mask, a0, a1, a2);
    const int cnt = popcnt32(mask);
    if (cnt < minLineFree) minLineFree = cnt;
  }

  const uint32_t full = (1u << n) - 1u;
  for (int c = 0; c < n; ++c) {
    const uint64_t v = ((a0 >> c) & kOnes) | (((a1 >> c) & kOnes) << 4) | (((a2 >> c) & kOnes) << 8);
    const uint32_t cm = static_cast<uint32_t>((v * kColPack) >> 48) & full;
    if (cm == 0) return {};
    const int cnt = popcnt32(cm);
    if (cnt < minLineFree) minLineFree = cnt;
  }

  if (n == 1) {
    std::vector<std::vector<int>> out;
    out.reserve(1);
    out.emplace_back(1, 0);
    if (snapshotsEnabled()) emitSnapshotCold(out[0], 1);
    return out;
  }
  if (n < 4) return {};

  const bool useD4 = (holeCount == 0 || (minLineFree >= 3 && holeCount * 8 <= n * n));
  if (useD4) {
    return solveSparseD4(n, holeCount, a0, a1, a2);
  }

  int rem = n;
  uint32_t rowMask = 0;
  uint32_t colMask = 0;
  uint64_t packed = 0;
  uint64_t d0 = a0, d1 = a1, d2 = a2;

  if (minLineFree == 1) {
    while (rem > 0) {
      if ((~(d0 + k7FFF) | ~(d1 + k7FFF) | ~(d2 + k7FFF)) & kHigh) return {};
      const uint64_t y0 = d0 & (d0 - kOnes);
      const uint64_t y1 = d1 & (d1 - kOnes);
      const uint64_t y2 = d2 & (d2 - kOnes);
      const uint64_t o0 = ~(y0 + k7FFF) & kHigh;
      const uint64_t o1 = ~(y1 + k7FFF) & kHigh;
      const uint64_t o2 = ~(y2 + k7FFF) & kHigh;
      if (o0 | o1 | o2) {
        const uint64_t ow = o1 ? o1 : (o0 ? o0 : o2);
        const uint64_t dw = o1 ? d1 : (o0 ? d0 : d2);
        const int l = ctz64(ow) >> 4;
        const int r = (o1 ? 4 : (o0 ? 0 : 8)) + l;
        const uint32_t cb = static_cast<uint32_t>((dw >> (l << 4)) & 0xFFFu);
        const int c = ctzBit32(cb);
        --rem;
        rowMask |= (1u << r);
        colMask |= cb;
        placeReg(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }
      const uint64_t o01 = d0 | d1;
      const uint64_t t01 = d0 & d1;
      const uint64_t once4 = o01 | d2;
      const uint64_t twice4 = t01 | (o01 & d2);
      const uint32_t oA = static_cast<uint32_t>(once4);
      const uint32_t oB = static_cast<uint32_t>(once4 >> 32);
      const uint32_t tA = static_cast<uint32_t>(twice4);
      const uint32_t tB = static_cast<uint32_t>(twice4 >> 32);
      const uint32_t once2 = oA | oB;
      const uint32_t twice2 = tA | tB | (oA & oB);
      const uint32_t onceLo = once2 & 0xFFFu;
      const uint32_t onceHi = (once2 >> 16) & 0xFFFu;
      const uint32_t once = onceLo | onceHi;
      if ((once | colMask) != full) return {};
      const uint32_t twiceLo = twice2 & 0xFFFu;
      const uint32_t twiceHi = (twice2 >> 16) & 0xFFFu;
      const uint32_t twice = twiceLo | twiceHi | (onceLo & onceHi);
      const uint32_t uniqueCols = once & ~twice;
      if (!uniqueCols) break;
      const uint32_t cb = uniqueCols & (~uniqueCols + 1u);
      const int c = ctzBit32(cb);
      const uint64_t cm = static_cast<uint64_t>(cb) * kOnes;
      const uint64_t w1 = d1 & cm;
      const uint64_t w0 = d0 & cm;
      const uint64_t w = w1 ? w1 : (w0 ? w0 : (d2 & cm));
      const int r = (w1 ? 4 : (w0 ? 0 : 8)) + (ctz64(w) >> 4);
      --rem;
      rowMask |= (1u << r);
      colMask |= cb;
      placeReg(r, c, d0, d1, d2);
      packed |= static_cast<uint64_t>(c) << (r << 2);
    }
    if (rem == 0) {
      std::vector<std::vector<int>> solutions;
      solutions.reserve(1);
      emitPackedDirect(packed, n, snapshotsEnabled(), solutions);
      return solutions;
    }
    if (rem == 2) {
      const uint32_t fr = full ^ rowMask;
      const uint32_t rb0 = fr & (~fr + 1u);
      const int r0 = ctzBit32(rb0), r1 = ctzBit32(fr ^ rb0);
      const uint32_t fc = full ^ colMask;
      const uint32_t cb0 = fc & (~fc + 1u), cb1 = fc ^ cb0;
      const int c0 = ctzBit32(cb0), c1 = ctzBit32(cb1);
      if (r1 - r0 == c1 - c0) return {};
      const uint32_t av0 = getLane(r0, d0, d1, d2);
      const uint32_t av1 = getLane(r1, d0, d1, d2);
      const bool ok0 = ((av0 & cb0) != 0u) && ((av1 & cb1) != 0u);
      const bool ok1 = ((av0 & cb1) != 0u) && ((av1 & cb0) != 0u);
      if (!ok0 && !ok1) return {};
      std::vector<std::vector<int>> solutions;
      solutions.reserve((ok0 ? 1u : 0u) + (ok1 ? 1u : 0u));
      const bool debug = snapshotsEnabled();
      if (ok0) {
        emitPackedDirect(packed | (static_cast<uint64_t>(c0) << (r0 << 2)) |
                         (static_cast<uint64_t>(c1) << (r1 << 2)), n, debug, solutions);
      }
      if (ok1) {
        emitPackedDirect(packed | (static_cast<uint64_t>(c1) << (r0 << 2)) |
                         (static_cast<uint64_t>(c0) << (r1 << 2)), n, debug, solutions);
      }
      return solutions;
    }
  }

  if (minLineFree == 1 || minLineFree < (rem + 1) / 2) {
    if (!hasPerfectMatchingReg(full ^ rowMask, d0, d1, d2)) return {};
  }

  return solveGeneralSwar(n, rem, full, rowMask, colMask, d0, d1, d2, packed);
}
