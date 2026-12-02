// CPU-Fastest Holes N-Queens solver (N <= 12) — C2C:
// Zero-rowSent 0x0000-placed SWAR D4-AlgX (template<12,11> + compact N<=10 SwarSmall kCap=100),
// Hot inner deadRow+rem2+forcedRow cascade + C13 (tw1->c2Cent->tw02->c2Outer) with merged
// single branchRow/branchCol recursion sites + cold noinline center-weighted bidirectional MRV
// (pop*3 + centerDist, mode-tuned rem >= N-3 for D4 / N-5 for General), un-forced c1 in c0=1,
// split NoTie/Tie dfs + in-place postFilterHoles, H*7 <= N^2 crossover, and isolated stack frames.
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
constexpr uint64_t k3FFF = 0x3FFF3FFF3FFF3FFFULL;
constexpr uint64_t k4000 = 0x4000400040004000ULL;
constexpr uint64_t kData = 0x0FFF0FFF0FFF0FFFULL;
constexpr uint64_t kColPack = 0x0001000200040008ULL;
constexpr uint64_t kDiagMain = 0x0008000400020001ULL;
constexpr uint64_t kDiagAnti = 0x0001000200040008ULL;

// Pure ISO C++17 fallback (not always_inline so LLVM LoopIdiomRecognize lowers to i32.popcnt/ctz).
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

// Unplaced rows carry bit 14 (0x4000); placed / unused rows are 0x0000 (zero rowSent!).
__attribute__((always_inline)) inline void setLane(int r, uint32_t mask, uint64_t& d0, uint64_t& d1,
                                                   uint64_t& d2) {
  const int sh = (r & 3) << 4;
  const uint64_t clr = ~(0xFFFFULL << sh);
  const uint64_t val = static_cast<uint64_t>(mask | 0x4000u) << sh;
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
  const uint64_t clr = ~(0xFFFFULL << ((r & 3) << 4));
  if (r < 4) d0 &= clr;
  else if (r < 8) d1 &= clr;
  else d2 &= clr;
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
  out.emplace_back(static_cast<size_t>(n));
  int* dst = out.back().data();
  uint64_t p = packed;
  for (int r = 0; r < n; ++r) {
    dst[r] = static_cast<int>(p & 0xFu);
    p >>= 4;
  }
  if (debug) emitSnapshotCold(out.back(), out.size());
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

struct CellAtk {
  uint64_t m0, m1, m2;
};

enum LeafMode {
  kGenBuf = 0,
  kGenEmit = 1,
  kD4NoTie = 2,
  kD4Tie = 3,
};

// ---- Compile-Time Specialized Engine for N = 12 (1800) and N = 11 (360) ----

template <int N, size_t BufCap>
struct SwarSpec {
  static constexpr int M = N - 1;
  static constexpr uint32_t kFull = (1u << N) - 1u;
  static constexpr uint32_t kCent = (N == 12) ? 0x00F0u : 0x0078u;

  int curK = 0;
  uint8_t killMask[N][N]{};
  CellAtk atk[N][N];

  uint64_t buf[BufCap];
  size_t cnt = 0;
  size_t total = 0;
  std::vector<std::vector<int>>* out = nullptr;
  bool debug = false;

  void buildTables(bool activeOnly, uint64_t a0, uint64_t a1, uint64_t a2) {
    for (int r = 0; r < N; ++r) {
      uint32_t cols = activeOnly ? getLane(r, a0, a1, a2) : kFull;
      const uint64_t rClear = ~(0xFFFFULL << ((r & 3) << 4));
      while (cols) {
        const uint32_t cb = cols & (~cols + 1u);
        cols ^= cb;
        const int c = ctzBit32(cb);
        const uint64_t colMask4 = static_cast<uint64_t>(cb) * kOnes;
        uint64_t w0 = ~killWord(0, r, c, colMask4);
        uint64_t w1 = ~killWord(4, r, c, colMask4);
        uint64_t w2 = ~killWord(8, r, c, colMask4);
        if (r < 4) w0 &= rClear;
        else if (r < 8) w1 &= rClear;
        else w2 &= rClear;
        atk[r][c] = {w0, w1, w2};
      }
    }
  }

  // Pure 3-load 3-AND place (zero rowSent table, zero ORs!).
  __attribute__((always_inline)) inline void place(int r, int c, uint64_t& d0, uint64_t& d1,
                                                   uint64_t& d2) const {
    const CellAtk& a = atk[r][c];
    d0 &= a.m0;
    d1 &= a.m1;
    d2 &= a.m2;
  }

  // Encoding in buf[0..cnt-1]: top byte 0 => full 8-way orbit (0xFF); else 1..254 mask.
  __attribute__((noinline)) void onCornerTie(uint64_t packed) {
    uint64_t inv = 0;
    uint64_t p = packed;
    for (int r = 0; r < N; ++r) {
      const int c = static_cast<int>(p & 0xFu);
      p >>= 4;
      inv |= static_cast<uint64_t>(r) << (c << 2);
    }
    int cmp = 0;
    for (int r = 2; r < N; ++r) {
      const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
      const int ir = static_cast<int>((inv >> (r << 2)) & 0xFu);
      if (ir != qr) {
        cmp = (ir < qr) ? -1 : 1;
        break;
      }
    }
    if (cmp < 0) return;
    if (cmp == 0) {
      buf[cnt++] = packed | (0x69ULL << 48);
      total += 4;
    } else {
      buf[cnt++] = packed;
      total += 8;
    }
  }

  __attribute__((noinline)) void onTieOut(uint64_t packed) {
    const int k = curK;
    if (k == 0) {
      const int c1 = static_cast<int>((packed >> 4) & 0xFu);
      if (static_cast<int>((packed >> (c1 << 2)) & 0xFu) != 1) {
        buf[cnt++] = packed;
        total += 8;
        return;
      }
      onCornerTie(packed);
      return;
    }
    const int mk = M - k;
    const int qM = static_cast<int>((packed >> (M << 2)) & 0xFu);
    const int qK = static_cast<int>((packed >> (k << 2)) & 0xFu);
    const int qMK = static_cast<int>((packed >> (mk << 2)) & 0xFu);
    if (!((qM == mk) | (qMK == 0) | (qK == M))) {
      buf[cnt++] = packed;
      total += 8;
      return;
    }
    const bool t180 = (qM == mk);
    const bool tR90 = (qMK == 0);
    const bool tR270 = (qK == M);
    bool sym180 = false;
    bool sym90 = false;
    if (t180) {
      int cmp = 0;
      for (int r = 1; r <= M; ++r) {
        const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
        const int t = M - static_cast<int>((packed >> ((M - r) << 2)) & 0xFu);
        if (t != qr) {
          cmp = (t < qr) ? -1 : 1;
          break;
        }
      }
      if (cmp < 0) return;
      sym180 = (cmp == 0);
    }
    if (tR90 | tR270) {
      uint64_t inv = 0;
      uint64_t p = packed;
      for (int r = 0; r < N; ++r) {
        const int c = static_cast<int>(p & 0xFu);
        p >>= 4;
        inv |= static_cast<uint64_t>(r) << (c << 2);
      }
      if (tR90) {
        int cmp = 0;
        for (int r = 1; r <= M; ++r) {
          const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
          const int t = M - static_cast<int>((inv >> (r << 2)) & 0xFu);
          if (t != qr) {
            cmp = (t < qr) ? -1 : 1;
            break;
          }
        }
        if (cmp < 0) return;
        if (cmp == 0) sym90 = true;
      }
      if (tR270) {
        int cmp = 0;
        for (int r = 1; r <= M; ++r) {
          const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
          const int t = static_cast<int>((inv >> ((M - r) << 2)) & 0xFu);
          if (t != qr) {
            cmp = (t < qr) ? -1 : 1;
            break;
          }
        }
        if (cmp < 0) return;
        if (cmp == 0) sym90 = true;
      }
    }
    if (sym90) {
      buf[cnt++] = packed | (0x03ULL << 48);
      total += 2;
    } else if (sym180) {
      buf[cnt++] = packed | (0x33ULL << 48);
      total += 4;
    } else {
      buf[cnt++] = packed;
      total += 8;
    }
  }

  template <int Mode>
  __attribute__((always_inline)) inline void onLeaf(uint64_t packed) {
    if constexpr (Mode == kD4NoTie) {
      buf[cnt++] = packed;
      total += 8;
    } else if constexpr (Mode == kD4Tie) {
      onTieOut(packed);
    } else if constexpr (Mode == kGenBuf) {
      if (total < BufCap) buf[total] = packed;
      ++total;
    } else {
      emitPackedDirect(packed, N, debug, *out);
    }
  }

  __attribute__((always_inline)) static inline int pickBestC(uint32_t cm) {
    if ((cm & (cm - 1u)) == 0u) return ctzBit32(cm);
    if constexpr (N == 12) {
      if (uint32_t t = cm & 0x060u) return ctzBit32(t);
      if (uint32_t t = cm & 0x090u) return ctzBit32(t);
      if (uint32_t t = cm & 0x108u) return ctzBit32(t);
      if (uint32_t t = cm & 0x204u) return ctzBit32(t);
      if (uint32_t t = cm & 0x402u) return ctzBit32(t);
      return ctzBit32(cm);
    } else {
      if (uint32_t t = cm & 0x020u) return ctzBit32(t);
      if (uint32_t t = cm & 0x050u) return ctzBit32(t);
      if (uint32_t t = cm & 0x088u) return ctzBit32(t);
      if (uint32_t t = cm & 0x104u) return ctzBit32(t);
      if (uint32_t t = cm & 0x202u) return ctzBit32(t);
      return ctzBit32(cm);
    }
  }

  // Cold noinline MRV fallback: center-weighted pop*3 + centerDist, mode-tuned bidir threshold.
  __attribute__((noinline)) uint32_t pickMRVCold(int rem, int bidirMin, uint32_t rowMask,
                                                 uint32_t colMask, uint64_t d0, uint64_t d1,
                                                 uint64_t d2) const {
    int bestIdx = -1;
    int bestKey = 100000;
    uint32_t bestMask = 0;
    bool isCol = false;
    uint32_t fr = kFull ^ rowMask;
    while (fr) {
      const uint32_t rb = fr & (~fr + 1u);
      fr ^= rb;
      const int r = ctzBit32(rb);
      const uint32_t av = getLane(r, d0, d1, d2);
      const int key = popcnt32(av) * 3 + centerDist(r, M);
      if (key < bestKey) {
        bestKey = key;
        bestIdx = r;
        bestMask = av;
      }
    }
    if (rem >= bidirMin) {
      uint32_t fc = kFull ^ colMask;
      while (fc) {
        const uint32_t cb = fc & (~fc + 1u);
        fc ^= cb;
        const int c = ctzBit32(cb);
        const uint64_t v = ((d0 >> c) & kOnes) | (((d1 >> c) & kOnes) << 4) |
                           (((d2 >> c) & kOnes) << 8);
        const uint32_t rmask = static_cast<uint32_t>((v * kColPack) >> 48);
        const int key = popcnt32(rmask) * 3 + centerDist(c, M);
        if (key < bestKey) {
          bestKey = key;
          bestIdx = c;
          bestMask = rmask;
          isCol = true;
        }
      }
    }
    return (static_cast<uint32_t>(isCol) << 28) | (static_cast<uint32_t>(bestIdx) << 16) | bestMask;
  }

  template <int Mode>
  void dfs(int rem, uint32_t rowMask, uint32_t colMask, uint64_t d0, uint64_t d1, uint64_t d2,
           uint64_t packed) {
    constexpr int kBidirMin = (Mode == kGenBuf || Mode == kGenEmit) ? (N - 5) : (N - 3);
    for (;;) {
      // Hot inner cascade: dead-row + rem==2 + forced-row ONLY.
      uint64_t u0, u1, u2, y0, y1, y2;
      for (;;) {
        if (((d0 + k3FFF) | (d1 + k3FFF) | (d2 + k3FFF)) & k4000) return;

        if (rem == 2) {
          const uint32_t fr = kFull ^ rowMask;
          const uint32_t rb0 = fr & (~fr + 1u);
          const int r0 = ctzBit32(rb0);
          const int r1 = ctzBit32(fr ^ rb0);
          const uint32_t fc = kFull ^ colMask;
          const uint32_t cb0 = fc & (~fc + 1u);
          const uint32_t cb1 = fc ^ cb0;
          const int c0 = ctzBit32(cb0);
          const int c1 = ctzBit32(cb1);
          if (r1 - r0 != c1 - c0) {
            const uint32_t av0 = getLane(r0, d0, d1, d2);
            const uint32_t av1 = getLane(r1, d0, d1, d2);
            if ((av0 & cb0) && (av1 & cb1)) {
              onLeaf<Mode>(packed | (static_cast<uint64_t>(c0) << (r0 << 2)) |
                           (static_cast<uint64_t>(c1) << (r1 << 2)));
            }
            if ((av0 & cb1) && (av1 & cb0)) {
              onLeaf<Mode>(packed | (static_cast<uint64_t>(c1) << (r0 << 2)) |
                           (static_cast<uint64_t>(c0) << (r1 << 2)));
            }
          }
          return;
        }

        u0 = (d0 >> 14) & kOnes;
        u1 = (d1 >> 14) & kOnes;
        u2 = (d2 >> 14) & kOnes;
        y0 = d0 & (d0 - u0);
        y1 = d1 & (d1 - u1);
        y2 = d2 & (d2 - u2);
        const uint64_t f0 = y0 + k3FFF;
        const uint64_t f1 = y1 + k3FFF;
        const uint64_t f2 = y2 + k3FFF;
        if (!((f0 | f1 | f2) & k4000)) break;

        const uint64_t o1 = f1 & k4000;
        const uint64_t o0 = f0 & k4000;
        const uint64_t ow = o1 ? o1 : (o0 ? o0 : (f2 & k4000));
        const uint64_t dw = o1 ? d1 : (o0 ? d0 : d2);
        const int l = ctz64(ow) >> 4;
        const int r = (o1 ? 4 : (o0 ? 0 : 8)) + l;
        const uint32_t cb = static_cast<uint32_t>((dw >> (l << 4)) & 0xFFFu);
        const int c = ctzBit32(cb);
        --rem;
        rowMask |= (1u << r);
        colMask |= cb;
        place(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
      }

      // Bit-parallel column dead-check & unique-column propagation.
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
      const uint32_t once = (once2 | (once2 >> 16)) & 0xFFFu;
      if ((once | colMask) != kFull) return;

      const uint32_t twice = (twice2 | (twice2 >> 16) | (once2 & (once2 >> 16))) & 0xFFFu;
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
        place(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }

      // 2-way branching (C13): tw1 -> c2Cent -> tw02 -> c2Outer, with single merged call sites.
      int brRow = -1;
      uint32_t brColMask = 0;
      if (const uint64_t tw1 = ((y1 & (y1 - u1)) + k3FFF) & k4000) {
        const uint32_t hi = static_cast<uint32_t>(tw1 >> 32);
        const uint32_t lo = static_cast<uint32_t>(tw1);
        if constexpr (N == 12) {
          brRow = (hi & 0x4000u) ? 6 : (lo & 0x40000000u) ? 5 : (hi & 0x40000000u) ? 7 : 4;
        } else {
          brRow = (lo & 0x40000000u) ? 5 : (hi & 0x4000u) ? 6 : (lo & 0x4000u) ? 4 : 7;
        }
      } else {
        const uint64_t thrice4 = t01 & d2;
        const uint32_t hA = static_cast<uint32_t>(thrice4);
        const uint32_t hB = static_cast<uint32_t>(thrice4 >> 32);
        const uint32_t thrice2 = (hA | hB) | (tA & oB) | (oA & tB);
        const uint32_t thrice = (thrice2 | (thrice2 >> 16) | (twice2 & (once2 >> 16)) |
                                 (once2 & (twice2 >> 16))) & 0xFFFu;
        const uint32_t c2 = twice & ~thrice;
        if (const uint32_t c2C = c2 & kCent) {
          brColMask = c2C;
        } else {
          const uint64_t tw0 = ((y0 & (y0 - u0)) + k3FFF) & k4000;
          const uint64_t tw2 = ((y2 & (y2 - u2)) + k3FFF) & k4000;
          if (tw0 | tw2) {
            if (tw0) {
              const uint32_t hi = static_cast<uint32_t>(tw0 >> 32);
              const uint32_t lo = static_cast<uint32_t>(tw0);
              brRow = (hi & 0x40000000u) ? 3 : (hi & 0x4000u) ? 2 : (lo & 0x40000000u) ? 1 : 0;
            } else {
              const uint32_t hi = static_cast<uint32_t>(tw2 >> 32);
              const uint32_t lo = static_cast<uint32_t>(tw2);
              brRow = (lo & 0x4000u) ? 8 : (lo & 0x40000000u) ? 9 : (hi & 0x4000u) ? 10 : 11;
            }
          } else if (c2) {
            brColMask = c2;
          }
        }
      }

      if (brRow >= 0) {
        const uint32_t av = getLane(brRow, d0, d1, d2);
        const uint32_t cb0 = av & (~av + 1u);
        const uint32_t cb1 = av ^ cb0;
        const int c0 = ctzBit32(cb0);
        const int c1 = ctzBit32(cb1);
        const uint32_t nRM = rowMask | (1u << brRow);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place(brRow, c0, nd0, nd1, nd2);
        dfs<Mode>(rem - 1, nRM, colMask | cb0, nd0, nd1, nd2,
                  packed | (static_cast<uint64_t>(c0) << (brRow << 2)));
        --rem;
        rowMask = nRM;
        colMask |= cb1;
        place(brRow, c1, d0, d1, d2);
        packed |= static_cast<uint64_t>(c1) << (brRow << 2);
        continue;
      }

      if (brColMask) {
        const int bestC = pickBestC(brColMask);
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
        place(r0, bestC, nd0, nd1, nd2);
        dfs<Mode>(rem - 1, rowMask | rb0, nCM, nd0, nd1, nd2,
                  packed | (static_cast<uint64_t>(bestC) << (r0 << 2)));
        --rem;
        rowMask |= rb1;
        colMask = nCM;
        place(r1, bestC, d0, d1, d2);
        packed |= static_cast<uint64_t>(bestC) << (r1 << 2);
        continue;
      }

      // Cold center-weighted bidirectional MRV fallback.
      const uint32_t res = pickMRVCold(rem, kBidirMin, rowMask, colMask, d0, d1, d2);
      const int idx = static_cast<int>((res >> 16) & 0xFu);
      uint32_t mask = res & 0xFFFu;
      if (res >> 28) {
        const uint32_t cb = 1u << idx;
        const uint32_t nCM = colMask | cb;
        while (mask) {
          const uint32_t rb = mask & (~mask + 1u);
          mask ^= rb;
          const int r = ctzBit32(rb);
          if (!mask) {
            --rem;
            rowMask |= rb;
            colMask = nCM;
            place(r, idx, d0, d1, d2);
            packed |= static_cast<uint64_t>(idx) << (r << 2);
            break;
          }
          uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
          place(r, idx, nd0, nd1, nd2);
          dfs<Mode>(rem - 1, rowMask | rb, nCM, nd0, nd1, nd2,
                    packed | (static_cast<uint64_t>(idx) << (r << 2)));
        }
      } else {
        const uint32_t nRM = rowMask | (1u << idx);
        while (mask) {
          const uint32_t cb = mask & (~mask + 1u);
          mask ^= cb;
          const int c = ctzBit32(cb);
          if (!mask) {
            --rem;
            rowMask = nRM;
            colMask |= cb;
            place(idx, c, d0, d1, d2);
            packed |= static_cast<uint64_t>(c) << (idx << 2);
            break;
          }
          uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
          place(idx, c, nd0, nd1, nd2);
          dfs<Mode>(rem - 1, nRM, colMask | cb, nd0, nd1, nd2,
                    packed | (static_cast<uint64_t>(c) << (idx << 2)));
        }
      }
    }
  }

  void runD4(bool hasHoles) {
    constexpr uint32_t noSides = kFull & ~(1u | (1u << M));

    // Family 1: Corner queen at (0, 0).
    if (!hasHoles || killMask[0][0] != 0xFFu) {
      for (int c1 = 2; c1 <= N - 2; ++c1) {
        const bool last = (c1 == N - 2);
        if (hasHoles) {
          uint32_t km = static_cast<uint32_t>(killMask[0][0]) |
                        static_cast<uint32_t>(killMask[1][c1]);
          if (last) km |= static_cast<uint32_t>(killMask[M][1]);
          if (km == 0xFFu) continue;
        }
        uint64_t d0 = 0, d1 = 0, d2 = 0;
        for (int r = 0; r < N; ++r) {
          uint32_t mask = (r >= 2 && r < c1) ? (kFull & ~2u) : kFull;
          if (last && r == M) mask = 2u;
          setLane(r, mask, d0, d1, d2);
        }
        place(0, 0, d0, d1, d2);
        place(1, c1, d0, d1, d2);
        if (last) {
          place(M, 1, d0, d1, d2);
          dfs<kD4NoTie>(N - 3, 3u | (1u << M), 3u | (1u << c1), d0, d1, d2,
                        (static_cast<uint64_t>(c1) << 4) | (1ULL << (M << 2)));
        } else {
          curK = 0;
          dfs<kD4Tie>(N - 2, 3u, 1u | (1u << c1), d0, d1, d2, static_cast<uint64_t>(c1) << 4);
        }
      }
    }

    // Family 2a: Nearest border queen at (0, 1).
    if (!hasHoles || killMask[0][1] != 0xFFu) {
      // Subcase 1 (UN-FORCED c1!): (1, M) forbidden and (M, M-1) forbidden -> provably tie-free!
      {
        uint64_t d0 = 0, d1 = 0, d2 = 0;
        for (int r = 0; r < M; ++r) {
          setLane(r, (r == 1) ? (kFull & ~(1u << M)) : kFull, d0, d1, d2);
        }
        setLane(M, noSides & ~(1u << (M - 1)), d0, d1, d2);
        place(0, 1, d0, d1, d2);
        dfs<kD4NoTie>(N - 1, 1u, 2u, d0, d1, d2, 1ULL);
      }

      // Subcase 2: (M, M-1) placed (t180 tie) -> enforce q[M-1] <= M - c1.
      if (!hasHoles || (killMask[0][1] | killMask[M][M - 1]) != 0xFFu) {
        curK = 1;
        for (int c1 = 3; c1 <= M - 2; ++c1) {
          if (hasHoles && (killMask[0][1] | killMask[1][c1] | killMask[M][M - 1]) == 0xFFu) {
            continue;
          }
          const uint32_t rM1Mask = kFull & ((1u << (M - c1 + 1)) - 1u);
          if (!rM1Mask) continue;
          uint64_t d0 = 0, d1 = 0, d2 = 0;
          for (int r = 0; r < M; ++r) setLane(r, (r == M - 1) ? rM1Mask : kFull, d0, d1, d2);
          setLane(M, 1u << (M - 1), d0, d1, d2);
          place(0, 1, d0, d1, d2);
          place(1, c1, d0, d1, d2);
          place(M, M - 1, d0, d1, d2);
          dfs<kD4Tie>(N - 3, 3u | (1u << M), 2u | (1u << c1) | (1u << (M - 1)), d0, d1, d2,
                      1ULL | (static_cast<uint64_t>(c1) << 4) |
                          (static_cast<uint64_t>(M - 1) << (M << 2)));
        }
        // c1 == M: (1, M) forces (M, M-1) by rot270 canonicality.
        if (!hasHoles || (killMask[0][1] | killMask[1][M] | killMask[M][M - 1]) != 0xFFu) {
          uint64_t d0 = 0, d1 = 0, d2 = 0;
          for (int r = 0; r < M; ++r) setLane(r, kFull, d0, d1, d2);
          setLane(M, 1u << (M - 1), d0, d1, d2);
          place(0, 1, d0, d1, d2);
          place(1, M, d0, d1, d2);
          place(M, M - 1, d0, d1, d2);
          dfs<kD4Tie>(N - 3, 3u | (1u << M), 2u | (1u << M) | (1u << (M - 1)), d0, d1, d2,
                      1ULL | (static_cast<uint64_t>(M) << 4) |
                          (static_cast<uint64_t>(M - 1) << (M << 2)));
        }
      }
    }

    // Family 2b: Nearest border queen at (0, c0), 2 <= c0 <= (N - 2) / 2.
    for (int c0 = 2; c0 <= (N - 2) / 2; ++c0) {
      if (hasHoles && killMask[0][c0] == 0xFFu) continue;
      if constexpr ((N & 1) == 0) {
        if (c0 == (N - 2) / 2) {
          const int cM = c0 + 1;
          if (hasHoles &&
              (killMask[0][c0] | killMask[M][cM] | killMask[cM][0] | killMask[c0][M]) == 0xFFu) {
            continue;
          }
          curK = c0;
          uint64_t d0 = 0, d1 = 0, d2 = 0;
          for (int r = 0; r < N; ++r) setLane(r, noSides, d0, d1, d2);
          place(0, c0, d0, d1, d2);
          place(M, cM, d0, d1, d2);
          place(cM, 0, d0, d1, d2);
          place(c0, M, d0, d1, d2);
          const uint32_t rm4 = 1u | (1u << M) | (1u << cM) | (1u << c0);
          const uint32_t cm4 = 1u | (1u << M) | (1u << c0) | (1u << cM);
          const uint64_t p4 = static_cast<uint64_t>(c0) |
                              (static_cast<uint64_t>(cM) << (M << 2)) |
                              (static_cast<uint64_t>(M) << (c0 << 2));
          dfs<kD4Tie>(N - 4, rm4, cm4, d0, d1, d2, p4);
          continue;
        }
      }

      const int mk = M - c0;
      const uint32_t botBase = ((1u << (N - 2 * c0)) - 1u) << c0;
      const uint32_t c1Base = noSides & ~((1u << c0) | (1u << (c0 - 1)) | (1u << (c0 + 1)));

      // Subcase 1: NO border tie -> forbid (M, mk), (mk, 0), (c0, M) -> ultra-lean kD4NoTie!
      {
        uint64_t d0 = 0, d1 = 0, d2 = 0;
        setLane(0, kFull, d0, d1, d2);
        for (int r = 1; r < M; ++r) {
          uint32_t mask = (r < c0 || r >= N - c0) ? noSides : kFull;
          if (r == mk) mask &= ~1u;
          if (r == c0) mask &= ~(1u << M);
          setLane(r, mask, d0, d1, d2);
        }
        setLane(M, botBase & ~(1u << mk), d0, d1, d2);
        place(0, c0, d0, d1, d2);
        dfs<kD4NoTie>(N - 1, 1u, 1u << c0, d0, d1, d2, static_cast<uint64_t>(c0));
      }

      curK = c0;
      // Subcase 2a: (M, mk) IS placed (t180 tie) -> enforce q[M-1] <= M - c1.
      if (!hasHoles || (killMask[0][c0] | killMask[M][mk]) != 0xFFu) {
        uint32_t c1Mask = c1Base & ~(1u << mk);
        while (c1Mask) {
          const uint32_t cb1 = c1Mask & (~c1Mask + 1u);
          c1Mask ^= cb1;
          const int c1 = ctzBit32(cb1);
          if (hasHoles && (killMask[0][c0] | killMask[M][mk] | killMask[1][c1]) == 0xFFu) continue;
          const uint32_t rM1Mask = noSides & ((1u << (M - c1 + 1)) - 1u);
          if (!rM1Mask) continue;
          uint64_t d0 = 0, d1 = 0, d2 = 0;
          setLane(0, kFull, d0, d1, d2);
          for (int r = 1; r < M; ++r) {
            uint32_t mask = (r < c0 || r >= N - c0) ? noSides : kFull;
            if (r == M - 1) mask = rM1Mask;
            setLane(r, mask, d0, d1, d2);
          }
          setLane(M, 1u << mk, d0, d1, d2);
          place(0, c0, d0, d1, d2);
          place(M, mk, d0, d1, d2);
          place(1, c1, d0, d1, d2);
          dfs<kD4Tie>(N - 3, 3u | (1u << M), (1u << c0) | (1u << mk) | cb1, d0, d1, d2,
                      static_cast<uint64_t>(c0) | (static_cast<uint64_t>(c1) << 4) |
                          (static_cast<uint64_t>(mk) << (M << 2)));
        }
      }

      // Subcase 2b: (M, mk) forbidden, (mk, 0) IS placed (tR90 tie) -> rows > M - c1 forbid col 1.
      if (!hasHoles || (killMask[0][c0] | killMask[mk][0]) != 0xFFu) {
        uint32_t c1Mask = c1Base & ~(1u << (mk - 1));
        while (c1Mask) {
          const uint32_t cb1 = c1Mask & (~c1Mask + 1u);
          c1Mask ^= cb1;
          const int c1 = ctzBit32(cb1);
          if (hasHoles && (killMask[0][c0] | killMask[mk][0] | killMask[1][c1]) == 0xFFu) continue;
          uint64_t d0 = 0, d1 = 0, d2 = 0;
          setLane(0, kFull, d0, d1, d2);
          for (int r = 1; r < M; ++r) {
            uint32_t mask = (r < c0 || r >= N - c0) ? noSides : kFull;
            if (r > M - c1) mask &= ~2u;
            setLane(r, mask, d0, d1, d2);
          }
          uint32_t mMask = botBase & ~(1u << mk);
          if (M > M - c1) mMask &= ~2u;
          setLane(M, mMask, d0, d1, d2);
          place(0, c0, d0, d1, d2);
          place(mk, 0, d0, d1, d2);
          place(1, c1, d0, d1, d2);
          dfs<kD4Tie>(N - 3, 3u | (1u << mk), (1u << c0) | 1u | cb1, d0, d1, d2,
                      static_cast<uint64_t>(c0) | (static_cast<uint64_t>(c1) << 4));
        }
      }

      // Subcase 2c: (M, mk) & (mk, 0) forbidden, (c0, M) IS placed (tR270 tie).
      if (!hasHoles || (killMask[0][c0] | killMask[c0][M]) != 0xFFu) {
        uint32_t c1Mask = c1Base;
        if (mk + 1 < N) c1Mask &= ~(1u << (mk + 1));
        c1Mask &= ~(1u << (M - 1));
        while (c1Mask) {
          const uint32_t cb1 = c1Mask & (~c1Mask + 1u);
          c1Mask ^= cb1;
          const int c1 = ctzBit32(cb1);
          if (hasHoles && (killMask[0][c0] | killMask[c0][M] | killMask[1][c1]) == 0xFFu) continue;
          uint64_t d0 = 0, d1 = 0, d2 = 0;
          setLane(0, kFull, d0, d1, d2);
          for (int r = 1; r < M; ++r) {
            uint32_t mask = (r < c0 || r >= N - c0) ? noSides : kFull;
            if (r == mk) mask &= ~1u;
            if (r >= 2 && r < c1) mask &= ~(1u << (M - 1));
            setLane(r, mask, d0, d1, d2);
          }
          setLane(M, botBase & ~(1u << mk), d0, d1, d2);
          place(0, c0, d0, d1, d2);
          place(c0, M, d0, d1, d2);
          place(1, c1, d0, d1, d2);
          dfs<kD4Tie>(N - 3, 3u | (1u << c0), (1u << c0) | (1u << M) | cb1, d0, d1, d2,
                      static_cast<uint64_t>(c0) | (static_cast<uint64_t>(c1) << 4) |
                          (static_cast<uint64_t>(M) << (c0 << 2)));
        }
      }
    }
  }

  // 100% in-place linear post-filter of canonical orbits in buf[0..cnt-1] (0 B extra stack!).
  void postFilterHoles(int holeCount, const uint8_t* hRow, const uint8_t* hCol) {
    size_t outCnt = 0;
    size_t outTotal = 0;
    if (holeCount == 1) {
      const int hr = hRow[0], hc = hCol[0], mr = M - hr, mc = M - hc;
      const int shr = hr << 2, smr = mr << 2, shc = hc << 2, smc = mc << 2;
      for (size_t i = 0; i < cnt; ++i) {
        const uint64_t e = buf[i];
        const uint32_t top = static_cast<uint32_t>(e >> 48);
        const uint32_t baseM = top ? top : 0xFFu;
        const int qhr = static_cast<int>((e >> shr) & 0xFu);
        const int qmr = static_cast<int>((e >> smr) & 0xFu);
        const int qhc = static_cast<int>((e >> shc) & 0xFu);
        const int qmc = static_cast<int>((e >> smc) & 0xFu);
        const uint32_t kill =
            static_cast<uint32_t>(qhr == hc) | (static_cast<uint32_t>(qhr == mc) << 1) |
            (static_cast<uint32_t>(qmr == hc) << 2) | (static_cast<uint32_t>(qmr == mc) << 3) |
            (static_cast<uint32_t>(qhc == hr) << 4) | (static_cast<uint32_t>(qmc == hr) << 5) |
            (static_cast<uint32_t>(qhc == mr) << 6) | (static_cast<uint32_t>(qmc == mr) << 7);
        const uint32_t alive = baseM & ~kill;
        if (alive == 0xFFu) {
          buf[outCnt++] = e & 0xFFFFFFFFFFFFULL;
          outTotal += 8;
        } else if (alive) {
          buf[outCnt++] = (e & 0xFFFFFFFFFFFFULL) | (static_cast<uint64_t>(alive) << 48);
          outTotal += static_cast<size_t>(popcnt32(alive));
        }
      }
    } else if (holeCount == 2) {
      const int hr0 = hRow[0], hc0 = hCol[0], mr0 = M - hr0, mc0 = M - hc0;
      const int hr1 = hRow[1], hc1 = hCol[1], mr1 = M - hr1, mc1 = M - hc1;
      for (size_t i = 0; i < cnt; ++i) {
        const uint64_t e = buf[i];
        const uint32_t top = static_cast<uint32_t>(e >> 48);
        uint32_t alive = top ? top : 0xFFu;
        {
          const int qhr = static_cast<int>((e >> (hr0 << 2)) & 0xFu);
          const int qmr = static_cast<int>((e >> (mr0 << 2)) & 0xFu);
          const int qhc = static_cast<int>((e >> (hc0 << 2)) & 0xFu);
          const int qmc = static_cast<int>((e >> (mc0 << 2)) & 0xFu);
          alive &= ~(static_cast<uint32_t>(qhr == hc0) | (static_cast<uint32_t>(qhr == mc0) << 1) |
                     (static_cast<uint32_t>(qmr == hc0) << 2) | (static_cast<uint32_t>(qmr == mc0) << 3) |
                     (static_cast<uint32_t>(qhc == hr0) << 4) | (static_cast<uint32_t>(qmc == hr0) << 5) |
                     (static_cast<uint32_t>(qhc == mr0) << 6) | (static_cast<uint32_t>(qmc == mr0) << 7));
          if (!alive) continue;
        }
        {
          const int qhr = static_cast<int>((e >> (hr1 << 2)) & 0xFu);
          const int qmr = static_cast<int>((e >> (mr1 << 2)) & 0xFu);
          const int qhc = static_cast<int>((e >> (hc1 << 2)) & 0xFu);
          const int qmc = static_cast<int>((e >> (mc1 << 2)) & 0xFu);
          alive &= ~(static_cast<uint32_t>(qhr == hc1) | (static_cast<uint32_t>(qhr == mc1) << 1) |
                     (static_cast<uint32_t>(qmr == hc1) << 2) | (static_cast<uint32_t>(qmr == mc1) << 3) |
                     (static_cast<uint32_t>(qhc == hr1) << 4) | (static_cast<uint32_t>(qmc == hr1) << 5) |
                     (static_cast<uint32_t>(qhc == mr1) << 6) | (static_cast<uint32_t>(qmc == mr1) << 7));
        }
        if (alive == 0xFFu) {
          buf[outCnt++] = e & 0xFFFFFFFFFFFFULL;
          outTotal += 8;
        } else if (alive) {
          buf[outCnt++] = (e & 0xFFFFFFFFFFFFULL) | (static_cast<uint64_t>(alive) << 48);
          outTotal += static_cast<size_t>(popcnt32(alive));
        }
      }
    } else {
      for (size_t i = 0; i < cnt; ++i) {
        const uint64_t e = buf[i];
        const uint32_t top = static_cast<uint32_t>(e >> 48);
        uint32_t alive = top ? top : 0xFFu;
        alive &= ~(static_cast<uint32_t>(killMask[0][e & 0xFu]) |
                   static_cast<uint32_t>(killMask[1][(e >> 4) & 0xFu]) |
                   static_cast<uint32_t>(killMask[2][(e >> 8) & 0xFu]) |
                   static_cast<uint32_t>(killMask[3][(e >> 12) & 0xFu]));
        if (!alive) continue;
        alive &= ~(static_cast<uint32_t>(killMask[4][(e >> 16) & 0xFu]) |
                   static_cast<uint32_t>(killMask[5][(e >> 20) & 0xFu]) |
                   static_cast<uint32_t>(killMask[6][(e >> 24) & 0xFu]) |
                   static_cast<uint32_t>(killMask[7][(e >> 28) & 0xFu]));
        if (!alive) continue;
        uint32_t kTail = static_cast<uint32_t>(killMask[8][(e >> 32) & 0xFu]) |
                         static_cast<uint32_t>(killMask[9][(e >> 36) & 0xFu]);
        if constexpr (N >= 11) kTail |= static_cast<uint32_t>(killMask[10][(e >> 40) & 0xFu]);
        if constexpr (N == 12) kTail |= static_cast<uint32_t>(killMask[11][(e >> 44) & 0xFu]);
        alive &= ~kTail;
        if (alive == 0xFFu) {
          buf[outCnt++] = e & 0xFFFFFFFFFFFFULL;
          outTotal += 8;
        } else if (alive) {
          buf[outCnt++] = (e & 0xFFFFFFFFFFFFULL) | (static_cast<uint64_t>(alive) << 48);
          outTotal += static_cast<size_t>(popcnt32(alive));
        }
      }
    }
    cnt = outCnt;
    total = outTotal;
  }

  std::vector<std::vector<int>> materializeD4() const {
    std::vector<std::vector<int>> solutions;
    if (total == 0) return solutions;
    solutions.reserve(total);
    const bool dbg = snapshotsEnabled();
    int dummy[N];

    for (size_t i = 0; i < cnt; ++i) {
      const uint64_t e = buf[i];
      const uint32_t mask = static_cast<uint32_t>(e >> 48);
      if (mask == 0u) {
        const size_t base = solutions.size();
        solutions.emplace_back(N);
        solutions.emplace_back(N);
        solutions.emplace_back(N);
        solutions.emplace_back(N);
        solutions.emplace_back(N);
        solutions.emplace_back(N);
        solutions.emplace_back(N);
        solutions.emplace_back(N);
        int* a0 = solutions[base + 0].data();
        int* a1 = solutions[base + 1].data();
        int* a2 = solutions[base + 2].data();
        int* a3 = solutions[base + 3].data();
        int* a4 = solutions[base + 4].data();
        int* a5 = solutions[base + 5].data();
        int* a6 = solutions[base + 6].data();
        int* a7 = solutions[base + 7].data();
        uint64_t p = e;
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(p & 0xFu);
          p >>= 4;
          const int mr = M - r;
          const int mc = M - c;
          a0[r] = c;
          a1[r] = mc;
          a2[mr] = c;
          a3[mr] = mc;
          a4[c] = r;
          a5[c] = mr;
          a6[mc] = r;
          a7[mc] = mr;
        }
        if (dbg) {
          for (int k = 0; k < 8; ++k) emitSnapshotCold(solutions[base + k], base + k + 1u);
        }
      } else if ((mask & (mask - 1u)) == 0u) {
        const int k = ctzBit32(mask);
        solutions.emplace_back(N);
        int* d = solutions.back().data();
        uint64_t p = e;
        if (k < 4) {
          for (int r = 0; r < N; ++r) {
            const int c = static_cast<int>(p & 0xFu);
            p >>= 4;
            d[(k & 2) ? (M - r) : r] = (k & 1) ? (M - c) : c;
          }
        } else {
          for (int r = 0; r < N; ++r) {
            const int c = static_cast<int>(p & 0xFu);
            p >>= 4;
            d[(k & 2) ? (M - c) : c] = (k & 1) ? (M - r) : r;
          }
        }
        if (dbg) emitSnapshotCold(solutions.back(), solutions.size());
      } else {
        const size_t base = solutions.size();
        int *a0 = dummy, *a1 = dummy, *a2 = dummy, *a3 = dummy;
        int *a4 = dummy, *a5 = dummy, *a6 = dummy, *a7 = dummy;
        if (mask & 1u) { solutions.emplace_back(N); a0 = solutions.back().data(); }
        if (mask & 2u) { solutions.emplace_back(N); a1 = solutions.back().data(); }
        if (mask & 4u) { solutions.emplace_back(N); a2 = solutions.back().data(); }
        if (mask & 8u) { solutions.emplace_back(N); a3 = solutions.back().data(); }
        if (mask & 16u) { solutions.emplace_back(N); a4 = solutions.back().data(); }
        if (mask & 32u) { solutions.emplace_back(N); a5 = solutions.back().data(); }
        if (mask & 64u) { solutions.emplace_back(N); a6 = solutions.back().data(); }
        if (mask & 128u) { solutions.emplace_back(N); a7 = solutions.back().data(); }
        uint64_t p = e;
        for (int r = 0; r < N; ++r) {
          const int c = static_cast<int>(p & 0xFu);
          p >>= 4;
          const int mr = M - r;
          const int mc = M - c;
          a0[r] = c;
          a1[r] = mc;
          a2[mr] = c;
          a3[mr] = mc;
          a4[c] = r;
          a5[c] = mr;
          a6[mc] = r;
          a7[mc] = mr;
        }
        if (dbg) {
          for (size_t idx = base; idx < solutions.size(); ++idx) {
            emitSnapshotCold(solutions[idx], idx + 1u);
          }
        }
      }
    }
    return solutions;
  }
};

template <int N, size_t BufCap>
__attribute__((noinline)) std::vector<std::vector<int>> solveSpecD4(
    int holeCount, const std::vector<std::string>& grid) {
  SwarSpec<N, BufCap> s;
  s.buildTables(false, 0, 0, 0);
  uint8_t hRow[2]{};
  uint8_t hCol[2]{};
  if (holeCount > 0 && holeCount <= 2) {
    int hIdx = 0;
    for (int hr = 0; hr < N && hIdx < holeCount; ++hr) {
      const std::string& row = grid[hr];
      for (int hc = 0; hc < N; ++hc) {
        if (row[hc] != 'H') continue;
        hRow[hIdx] = static_cast<uint8_t>(hr);
        hCol[hIdx] = static_cast<uint8_t>(hc);
        ++hIdx;
        if (hIdx == holeCount) break;
      }
    }
  } else if (holeCount > 2) {
    constexpr int M = N - 1;
    for (int hr = 0; hr < N; ++hr) {
      const std::string& row = grid[hr];
      for (int hc = 0; hc < N; ++hc) {
        if (row[hc] != 'H') continue;
        s.killMask[hr][hc] |= 1u;
        s.killMask[hr][M - hc] |= 2u;
        s.killMask[M - hr][hc] |= 4u;
        s.killMask[M - hr][M - hc] |= 8u;
        s.killMask[hc][hr] |= 16u;
        s.killMask[M - hc][hr] |= 32u;
        s.killMask[hc][M - hr] |= 64u;
        s.killMask[M - hc][M - hr] |= 128u;
      }
    }
  }
  s.runD4(holeCount >= 4);
  if (holeCount > 0) s.postFilterHoles(holeCount, hRow, hCol);
  return s.materializeD4();
}

template <int N, size_t BufCap>
__attribute__((noinline)) std::vector<std::vector<int>> solveSpecGen(
    int rem, uint32_t rowMask, uint32_t colMask, uint64_t d0, uint64_t d1, uint64_t d2,
    uint64_t packed) {
  SwarSpec<N, BufCap> s;
  s.buildTables(true, d0, d1, d2);
  s.template dfs<kGenBuf>(rem, rowMask, colMask, d0, d1, d2, packed);
  std::vector<std::vector<int>> solutions;
  if (s.total == 0) return solutions;
  solutions.reserve(s.total);
  const bool dbg = snapshotsEnabled();
  if (s.total <= BufCap) {
    for (size_t i = 0; i < s.total; ++i) {
      solutions.emplace_back(N);
      int* dst = solutions.back().data();
      uint64_t p = s.buf[i];
      for (int r = 0; r < N; ++r) {
        dst[r] = static_cast<int>(p & 0xFu);
        p >>= 4;
      }
      if (dbg) emitSnapshotCold(solutions.back(), solutions.size());
    }
  } else {
    s.out = &solutions;
    s.debug = dbg;
    s.template dfs<kGenEmit>(rem, rowMask, colMask, d0, d1, d2, packed);
  }
  return solutions;
}

// ---- Compact Zero-rowSent Engine for N = 4..10 (2-word for N <= 8, ~3.4 KB stack) ----

struct SwarSmall {
  static constexpr size_t kCap = 100;
  int n = 0;
  int m = 0;
  int curK = 0;
  uint32_t full = 0;
  uint8_t centerDistTbl[10]{};
  uint8_t killMask[10][10]{};
  CellAtk atk[10][10];
  uint64_t buf[kCap];
  size_t cnt = 0;
  size_t total = 0;
  std::vector<std::vector<int>>* out = nullptr;
  bool debug = false;

  void buildTables(bool activeOnly, uint64_t a0, uint64_t a1, uint64_t a2) {
    for (int i = 0; i < n; ++i) {
      centerDistTbl[i] = static_cast<uint8_t>(centerDist(i, m));
    }
    for (int r = 0; r < n; ++r) {
      uint32_t cols = activeOnly ? getLane(r, a0, a1, a2) : full;
      const uint64_t rClear = ~(0xFFFFULL << ((r & 3) << 4));
      while (cols) {
        const uint32_t cb = cols & (~cols + 1u);
        cols ^= cb;
        const int c = ctzBit32(cb);
        const uint64_t colMask4 = static_cast<uint64_t>(cb) * kOnes;
        uint64_t w0 = ~killWord(0, r, c, colMask4);
        uint64_t w1 = ~killWord(4, r, c, colMask4);
        uint64_t w2 = (n > 8) ? ~killWord(8, r, c, colMask4) : ~0ULL;
        if (r < 4) w0 &= rClear;
        else if (r < 8) w1 &= rClear;
        else w2 &= rClear;
        atk[r][c] = {w0, w1, w2};
      }
    }
  }

  template <bool TwoWords>
  __attribute__((always_inline)) inline void place(int r, int c, uint64_t& d0, uint64_t& d1,
                                                   uint64_t& d2) const {
    const CellAtk& a = atk[r][c];
    d0 &= a.m0;
    d1 &= a.m1;
    if constexpr (!TwoWords) d2 &= a.m2;
  }

  __attribute__((noinline)) void onCornerTie(uint64_t packed) {
    uint64_t inv = 0, p = packed;
    for (int r = 0; r < n; ++r) { inv |= static_cast<uint64_t>(r) << ((p & 0xFu) << 2); p >>= 4; }
    int cmp = 0;
    for (int r = 2; r < n; ++r) {
      const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
      const int ir = static_cast<int>((inv >> (r << 2)) & 0xFu);
      if (ir != qr) { cmp = (ir < qr) ? -1 : 1; break; }
    }
    if (cmp < 0) return;
    if (cmp == 0) { buf[cnt++] = packed | (0x69ULL << 48); total += 4; }
    else { buf[cnt++] = packed; total += 8; }
  }

  __attribute__((noinline)) void onTieOut(uint64_t packed) {
    const int k = curK;
    if (k == 0) {
      const int c1 = static_cast<int>((packed >> 4) & 0xFu);
      if (static_cast<int>((packed >> (c1 << 2)) & 0xFu) != 1) { buf[cnt++] = packed; total += 8; return; }
      onCornerTie(packed);
      return;
    }
    const int mk = m - k;
    const int qM = static_cast<int>((packed >> (m << 2)) & 0xFu);
    const int qK = static_cast<int>((packed >> (k << 2)) & 0xFu);
    const int qMK = static_cast<int>((packed >> (mk << 2)) & 0xFu);
    if (!((qM == mk) | (qMK == 0) | (qK == m))) { buf[cnt++] = packed; total += 8; return; }
    const bool t180 = (qM == mk), tR90 = (qMK == 0), tR270 = (qK == m);
    bool s180 = false, s90 = false;
    if (t180) {
      int cmp = 0;
      for (int r = 1; r <= m; ++r) {
        const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
        const int t = m - static_cast<int>((packed >> ((m - r) << 2)) & 0xFu);
        if (t != qr) { cmp = (t < qr) ? -1 : 1; break; }
      }
      if (cmp < 0) return;
      s180 = (cmp == 0);
    }
    if (tR90 | tR270) {
      uint64_t inv = 0, p = packed;
      for (int r = 0; r < n; ++r) { inv |= static_cast<uint64_t>(r) << ((p & 0xFu) << 2); p >>= 4; }
      if (tR90) {
        int cmp = 0;
        for (int r = 1; r <= m; ++r) {
          const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
          const int t = m - static_cast<int>((inv >> (r << 2)) & 0xFu);
          if (t != qr) { cmp = (t < qr) ? -1 : 1; break; }
        }
        if (cmp < 0) return;
        if (cmp == 0) s90 = true;
      }
      if (tR270) {
        int cmp = 0;
        for (int r = 1; r <= m; ++r) {
          const int qr = static_cast<int>((packed >> (r << 2)) & 0xFu);
          const int t = static_cast<int>((inv >> ((m - r) << 2)) & 0xFu);
          if (t != qr) { cmp = (t < qr) ? -1 : 1; break; }
        }
        if (cmp < 0) return;
        if (cmp == 0) s90 = true;
      }
    }
    if (s90) { buf[cnt++] = packed | (0x03ULL << 48); total += 2; }
    else if (s180) { buf[cnt++] = packed | (0x33ULL << 48); total += 4; }
    else { buf[cnt++] = packed; total += 8; }
  }

  template <int Mode>
  __attribute__((always_inline)) inline void onLeaf(uint64_t packed) {
    if constexpr (Mode == kD4NoTie) {
      buf[cnt++] = packed;
      total += 8;
    } else if constexpr (Mode == kD4Tie) {
      onTieOut(packed);
    } else if constexpr (Mode == kGenBuf) {
      if (total < kCap) buf[total] = packed;
      ++total;
    } else {
      emitPackedDirect(packed, n, debug, *out);
    }
  }

  template <int Mode, bool TwoWords>
  void dfs(int rem, uint32_t rowMask, uint32_t colMask, uint64_t d0, uint64_t d1, uint64_t d2,
           uint64_t packed) {
    for (;;) {
      uint64_t u0, u1, u2 = 0, y0, y1, y2 = 0;
      for (;;) {
        if constexpr (TwoWords) {
          if (((d0 + k3FFF) | (d1 + k3FFF)) & k4000) return;
        } else {
          if (((d0 + k3FFF) | (d1 + k3FFF) | (d2 + k3FFF)) & k4000) return;
        }
        if (rem == 2) {
          const uint32_t fr = full ^ rowMask, rb0 = fr & (~fr + 1u);
          const int r0 = ctzBit32(rb0), r1 = ctzBit32(fr ^ rb0);
          const uint32_t fc = full ^ colMask, cb0 = fc & (~fc + 1u), cb1 = fc ^ cb0;
          const int c0 = ctzBit32(cb0), c1 = ctzBit32(cb1);
          if (r1 - r0 != c1 - c0) {
            const uint32_t av0 = getLane(r0, d0, d1, d2);
            const uint32_t av1 = getLane(r1, d0, d1, d2);
            if ((av0 & cb0) && (av1 & cb1))
              onLeaf<Mode>(packed | (static_cast<uint64_t>(c0) << (r0 << 2)) |
                           (static_cast<uint64_t>(c1) << (r1 << 2)));
            if ((av0 & cb1) && (av1 & cb0))
              onLeaf<Mode>(packed | (static_cast<uint64_t>(c1) << (r0 << 2)) |
                           (static_cast<uint64_t>(c0) << (r1 << 2)));
          }
          return;
        }
        u0 = (d0 >> 14) & kOnes;
        u1 = (d1 >> 14) & kOnes;
        y0 = d0 & (d0 - u0);
        y1 = d1 & (d1 - u1);
        const uint64_t f0 = y0 + k3FFF, f1 = y1 + k3FFF;
        uint64_t f2 = 0;
        if constexpr (!TwoWords) {
          u2 = (d2 >> 14) & kOnes;
          y2 = d2 & (d2 - u2);
          f2 = y2 + k3FFF;
        }
        if (!((f0 | f1 | f2) & k4000)) break;
        const uint64_t o1 = f1 & k4000, o0 = f0 & k4000;
        const uint64_t ow = o1 ? o1 : (o0 ? o0 : (f2 & k4000));
        const uint64_t dw = o1 ? d1 : (o0 ? d0 : d2);
        const int l = ctz64(ow) >> 4, r = (o1 ? 4 : (o0 ? 0 : 8)) + l;
        const uint32_t cb = static_cast<uint32_t>((dw >> (l << 4)) & 0xFFFu);
        const int c = ctzBit32(cb);
        --rem; rowMask |= (1u << r); colMask |= cb;
        place<TwoWords>(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
      }

      uint64_t once4, twice4, thrice4;
      if constexpr (TwoWords) {
        once4 = d0 | d1; twice4 = d0 & d1; thrice4 = 0ULL;
      } else {
        const uint64_t o01 = d0 | d1, t01 = d0 & d1;
        once4 = o01 | d2; twice4 = t01 | (o01 & d2); thrice4 = t01 & d2;
      }
      const uint32_t oA = static_cast<uint32_t>(once4), oB = static_cast<uint32_t>(once4 >> 32);
      const uint32_t tA = static_cast<uint32_t>(twice4), tB = static_cast<uint32_t>(twice4 >> 32);
      const uint32_t once2 = oA | oB, twice2 = tA | tB | (oA & oB);
      const uint32_t once = (once2 | (once2 >> 16)) & 0xFFFu;
      if ((once | colMask) != full) return;
      const uint32_t twice = (twice2 | (twice2 >> 16) | (once2 & (once2 >> 16))) & 0xFFFu;
      if (const uint32_t uniqueCols = once & ~twice) {
        const uint32_t cb = uniqueCols & (~uniqueCols + 1u);
        const int c = ctzBit32(cb);
        const uint64_t cm = static_cast<uint64_t>(cb) * kOnes;
        const uint64_t w1 = d1 & cm, w0 = d0 & cm;
        const uint64_t w = w1 ? w1 : (TwoWords || w0 ? w0 : (d2 & cm));
        const int r = (w1 ? 4 : (TwoWords || w0 ? 0 : 8)) + (ctz64(w) >> 4);
        --rem; rowMask |= (1u << r); colMask |= cb;
        place<TwoWords>(r, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (r << 2);
        continue;
      }

      auto branchRow = [&](int r, uint32_t av) __attribute__((always_inline)) {
        const uint32_t cb0 = av & (~av + 1u), cb1 = av ^ cb0;
        const int c0 = ctzBit32(cb0), c1 = ctzBit32(cb1), nRM = rowMask | (1u << r);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place<TwoWords>(r, c0, nd0, nd1, nd2);
        dfs<Mode, TwoWords>(rem - 1, nRM, colMask | cb0, nd0, nd1, nd2,
                            packed | (static_cast<uint64_t>(c0) << (r << 2)));
        --rem; rowMask = nRM; colMask |= cb1;
        place<TwoWords>(r, c1, d0, d1, d2);
        packed |= static_cast<uint64_t>(c1) << (r << 2);
      };

      const uint64_t tw1 = ((y1 & (y1 - u1)) + k3FFF) & k4000;
      const uint64_t tw0 = ((y0 & (y0 - u0)) + k3FFF) & k4000;
      const uint64_t tw2 = TwoWords ? 0ULL : (((y2 & (y2 - u2)) + k3FFF) & k4000);
      if (tw0 | tw1 | tw2) {
        int r;
        uint64_t dw;
        if (tw1) {
          const uint32_t hi = static_cast<uint32_t>(tw1 >> 32), lo = static_cast<uint32_t>(tw1);
          r = (lo & 0x4000u) ? 4 : (lo & 0x40000000u) ? 5 : (hi & 0x4000u) ? 6 : 7;
          dw = d1;
        } else if (tw0) {
          const uint32_t hi = static_cast<uint32_t>(tw0 >> 32), lo = static_cast<uint32_t>(tw0);
          r = (hi & 0x40000000u) ? 3 : (hi & 0x4000u) ? 2 : (lo & 0x40000000u) ? 1 : 0;
          dw = d0;
        } else {
          const uint32_t lo = static_cast<uint32_t>(tw2);
          r = (lo & 0x4000u) ? 8 : 9;
          dw = d2;
        }
        branchRow(r, static_cast<uint32_t>((dw >> ((r & 3) << 4)) & 0xFFFu));
        continue;
      }

      const uint32_t hA = static_cast<uint32_t>(thrice4), hB = static_cast<uint32_t>(thrice4 >> 32);
      const uint32_t thrice2 = (TwoWords ? 0u : (hA | hB)) | (tA & oB) | (oA & tB);
      const uint32_t thrice = (thrice2 | (thrice2 >> 16) | (twice2 & (once2 >> 16)) |
                               (once2 & (twice2 >> 16))) & 0xFFFu;
      if (const uint32_t c2 = twice & ~thrice) {
        uint32_t cm = c2;
        int bestC;
        if ((cm & (cm - 1u)) == 0u) bestC = ctzBit32(cm);
        else {
          bestC = -1; int bestD = 99;
          while (cm) {
            const uint32_t cb = cm & (~cm + 1u); cm ^= cb;
            const int c = ctzBit32(cb);
            if (centerDistTbl[c] < bestD) { bestD = centerDistTbl[c]; bestC = c; }
          }
        }
        const uint32_t cb = 1u << bestC, nCM = colMask | cb;
        uint64_t v = ((d0 >> bestC) & kOnes) | (((d1 >> bestC) & kOnes) << 4);
        if constexpr (!TwoWords) v |= (((d2 >> bestC) & kOnes) << 8);
        const uint32_t rmask = static_cast<uint32_t>((v * kColPack) >> 48);
        const uint32_t rb0 = rmask & (~rmask + 1u), rb1 = rmask ^ rb0;
        const int r0 = ctzBit32(rb0), r1 = ctzBit32(rb1);
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place<TwoWords>(r0, bestC, nd0, nd1, nd2);
        dfs<Mode, TwoWords>(rem - 1, rowMask | rb0, nCM, nd0, nd1, nd2,
                            packed | (static_cast<uint64_t>(bestC) << (r0 << 2)));
        --rem; rowMask |= rb1; colMask = nCM;
        place<TwoWords>(r1, bestC, d0, d1, d2);
        packed |= static_cast<uint64_t>(bestC) << (r1 << 2);
        continue;
      }

      int bestR = -1, bestKey = 100000;
      uint32_t bestAv = 0, fr = full ^ rowMask;
      while (fr) {
        const uint32_t rb = fr & (~fr + 1u); fr ^= rb;
        const int r = ctzBit32(rb);
        const uint32_t av = getLane(r, d0, d1, d2);
        const int key = popcnt32(av) * 3 + centerDistTbl[r];
        if (key < bestKey) { bestKey = key; bestR = r; bestAv = av; }
      }
      const uint32_t nRM = rowMask | (1u << bestR);
      uint32_t av = bestAv;
      while (av) {
        const uint32_t cb = av & (~av + 1u); av ^= cb;
        const int c = ctzBit32(cb);
        if (!av) {
          --rem; rowMask = nRM; colMask |= cb;
          place<TwoWords>(bestR, c, d0, d1, d2);
          packed |= static_cast<uint64_t>(c) << (bestR << 2);
          break;
        }
        uint64_t nd0 = d0, nd1 = d1, nd2 = d2;
        place<TwoWords>(bestR, c, nd0, nd1, nd2);
        dfs<Mode, TwoWords>(rem - 1, nRM, colMask | cb, nd0, nd1, nd2,
                            packed | (static_cast<uint64_t>(c) << (bestR << 2)));
      }
    }
  }

  template <bool TwoWords>
  void runD4(bool hasHoles) {
    if (!hasHoles || killMask[0][0] != 0xFFu) {
      for (int c1 = 2; c1 <= n - 2; ++c1) {
        const bool last = (n > 4 && c1 == n - 2);
        if (hasHoles) {
          uint32_t km = static_cast<uint32_t>(killMask[0][0]) | static_cast<uint32_t>(killMask[1][c1]);
          if (last) km |= static_cast<uint32_t>(killMask[m][1]);
          if (km == 0xFFu) continue;
        }
        uint64_t d0 = 0, d1 = 0, d2 = 0;
        for (int r = 0; r < n; ++r) {
          uint32_t mask = (r >= 2 && r < c1) ? (full & ~2u) : full;
          if (last && r == m) mask = 2u;
          setLane(r, mask, d0, d1, d2);
        }
        place<TwoWords>(0, 0, d0, d1, d2);
        place<TwoWords>(1, c1, d0, d1, d2);
        if (last) {
          place<TwoWords>(m, 1, d0, d1, d2);
          dfs<kD4NoTie, TwoWords>(n - 3, 3u | (1u << m), 3u | (1u << c1), d0, d1, d2,
                                  (static_cast<uint64_t>(c1) << 4) | (1ULL << (m << 2)));
        } else {
          curK = 0;
          dfs<kD4Tie, TwoWords>(n - 2, 3u, 1u | (1u << c1), d0, d1, d2,
                                static_cast<uint64_t>(c1) << 4);
        }
      }
    }
    const uint32_t noSides = full & ~(1u | (1u << m));
    if (!hasHoles || killMask[0][1] != 0xFFu) {
      for (int c1 = 3; c1 <= m; ++c1) {
        if (hasHoles && (killMask[0][1] | killMask[1][c1]) == 0xFFu) continue;
        curK = 1;
        uint64_t d0 = 0, d1 = 0, d2 = 0;
        for (int r = 0; r < n; ++r) {
          setLane(r, (r == m) ? (c1 == m ? (1u << (m - 1)) : noSides) : full, d0, d1, d2);
        }
        place<TwoWords>(0, 1, d0, d1, d2);
        place<TwoWords>(1, c1, d0, d1, d2);
        dfs<kD4Tie, TwoWords>(n - 2, 3u, 2u | (1u << c1), d0, d1, d2,
                              1ULL | (static_cast<uint64_t>(c1) << 4));
      }
    }
    for (int c0 = 2; c0 <= (n - 2) / 2; ++c0) {
      if (hasHoles && killMask[0][c0] == 0xFFu) continue;
      curK = c0;
      uint64_t d0 = 0, d1 = 0, d2 = 0;
      for (int r = 0; r < n; ++r) {
        uint32_t mask = full;
        if (r == m) mask = ((1u << (n - 2 * c0)) - 1u) << c0;
        else if (r >= 1 && (r < c0 || r >= n - c0)) mask = noSides;
        setLane(r, mask, d0, d1, d2);
      }
      place<TwoWords>(0, c0, d0, d1, d2);
      dfs<kD4Tie, TwoWords>(n - 1, 1u, 1u << c0, d0, d1, d2, static_cast<uint64_t>(c0));
    }
  }

  void postFilterHoles() {
    size_t outCnt = 0;
    size_t outTotal = 0;
    for (size_t i = 0; i < cnt; ++i) {
      const uint64_t e = buf[i];
      const uint32_t top = static_cast<uint32_t>(e >> 48);
      uint32_t alive = top ? top : 0xFFu;
      uint64_t p = e;
      for (int r = 0; r < n; ++r) {
        alive &= ~static_cast<uint32_t>(killMask[r][p & 0xFu]);
        p >>= 4;
        if (!alive) break;
      }
      if (alive == 0xFFu) {
        buf[outCnt++] = e & 0xFFFFFFFFFFFFULL;
        outTotal += 8;
      } else if (alive) {
        buf[outCnt++] = (e & 0xFFFFFFFFFFFFULL) | (static_cast<uint64_t>(alive) << 48);
        outTotal += static_cast<size_t>(popcnt32(alive));
      }
    }
    cnt = outCnt;
    total = outTotal;
  }

  std::vector<std::vector<int>> materializeD4() const {
    std::vector<std::vector<int>> solutions;
    if (total == 0) return solutions;
    solutions.reserve(total);
    const bool dbg = snapshotsEnabled();
    const size_t sn = static_cast<size_t>(n);
    int dummy[10];
    for (size_t i = 0; i < cnt; ++i) {
      const uint64_t e = buf[i];
      const uint32_t mask = static_cast<uint32_t>(e >> 48);
      if (mask == 0u) {
        const size_t base = solutions.size();
        for (int k = 0; k < 8; ++k) solutions.emplace_back(sn);
        int *a0=solutions[base].data(), *a1=solutions[base+1].data(), *a2=solutions[base+2].data(), *a3=solutions[base+3].data();
        int *a4=solutions[base+4].data(), *a5=solutions[base+5].data(), *a6=solutions[base+6].data(), *a7=solutions[base+7].data();
        uint64_t p = e;
        for (int r = 0; r < n; ++r) {
          const int c = static_cast<int>(p & 0xFu); p >>= 4;
          const int mr = m - r, mc = m - c;
          a0[r]=c; a1[r]=mc; a2[mr]=c; a3[mr]=mc; a4[c]=r; a5[c]=mr; a6[mc]=r; a7[mc]=mr;
        }
        if (dbg) for (int k = 0; k < 8; ++k) emitSnapshotCold(solutions[base + k], base + k + 1u);
      } else {
        const size_t base = solutions.size();
        int *a0=dummy, *a1=dummy, *a2=dummy, *a3=dummy, *a4=dummy, *a5=dummy, *a6=dummy, *a7=dummy;
        if (mask & 1u) { solutions.emplace_back(sn); a0 = solutions.back().data(); }
        if (mask & 2u) { solutions.emplace_back(sn); a1 = solutions.back().data(); }
        if (mask & 4u) { solutions.emplace_back(sn); a2 = solutions.back().data(); }
        if (mask & 8u) { solutions.emplace_back(sn); a3 = solutions.back().data(); }
        if (mask & 16u) { solutions.emplace_back(sn); a4 = solutions.back().data(); }
        if (mask & 32u) { solutions.emplace_back(sn); a5 = solutions.back().data(); }
        if (mask & 64u) { solutions.emplace_back(sn); a6 = solutions.back().data(); }
        if (mask & 128u) { solutions.emplace_back(sn); a7 = solutions.back().data(); }
        uint64_t p = e;
        for (int r = 0; r < n; ++r) {
          const int c = static_cast<int>(p & 0xFu); p >>= 4;
          const int mr = m - r, mc = m - c;
          a0[r]=c; a1[r]=mc; a2[mr]=c; a3[mr]=mc; a4[c]=r; a5[c]=mr; a6[mc]=r; a7[mc]=mr;
        }
        if (dbg) for (size_t idx = base; idx < solutions.size(); ++idx) emitSnapshotCold(solutions[idx], idx + 1u);
      }
    }
    return solutions;
  }
};

__attribute__((noinline)) std::vector<std::vector<int>> solveSmallD4(
    int n, int holeCount, const std::vector<std::string>& grid) {
  SwarSmall s;
  s.n = n; s.m = n - 1; s.full = (1u << n) - 1u;
  s.buildTables(false, 0, 0, 0);
  if (holeCount > 0) {
    const int m = n - 1;
    for (int hr = 0; hr < n; ++hr) {
      const std::string& row = grid[hr];
      for (int hc = 0; hc < n; ++hc) {
        if (row[hc] != 'H') continue;
        s.killMask[hr][hc] |= 1u; s.killMask[hr][m - hc] |= 2u;
        s.killMask[m - hr][hc] |= 4u; s.killMask[m - hr][m - hc] |= 8u;
        s.killMask[hc][hr] |= 16u; s.killMask[m - hc][hr] |= 32u;
        s.killMask[hc][m - hr] |= 64u; s.killMask[m - hc][m - hr] |= 128u;
      }
    }
  }
  if (n <= 8) s.runD4<true>(holeCount >= 4);
  else s.runD4<false>(holeCount >= 4);
  if (holeCount > 0) s.postFilterHoles();
  return s.materializeD4();
}

__attribute__((noinline)) std::vector<std::vector<int>> solveSmallGen(
    int n, int rem, uint32_t rowMask, uint32_t colMask, uint64_t d0, uint64_t d1, uint64_t d2,
    uint64_t packed) {
  SwarSmall s;
  s.n = n; s.m = n - 1; s.full = (1u << n) - 1u;
  s.buildTables(true, d0, d1, d2);
  if (n <= 8) s.dfs<kGenBuf, true>(rem, rowMask, colMask, d0, d1, d2, packed);
  else s.dfs<kGenBuf, false>(rem, rowMask, colMask, d0, d1, d2, packed);
  std::vector<std::vector<int>> solutions;
  if (s.total == 0) return solutions;
  solutions.reserve(s.total);
  const bool dbg = snapshotsEnabled();
  if (s.total <= SwarSmall::kCap) {
    const size_t sn = static_cast<size_t>(n);
    for (size_t i = 0; i < s.total; ++i) {
      solutions.emplace_back(sn);
      int* dst = solutions.back().data();
      uint64_t p = s.buf[i];
      for (int r = 0; r < n; ++r) { dst[r] = static_cast<int>(p & 0xFu); p >>= 4; }
      if (dbg) emitSnapshotCold(solutions.back(), solutions.size());
    }
  } else {
    s.out = &solutions; s.debug = dbg;
    if (n <= 8) s.dfs<kGenEmit, true>(rem, rowMask, colMask, d0, d1, d2, packed);
    else s.dfs<kGenEmit, false>(rem, rowMask, colMask, d0, d1, d2, packed);
  }
  return solutions;
}

}  // namespace

std::vector<std::vector<int>> solveHoles(int n, const std::vector<std::string>& grid) {
  if (n <= 0 || n > kMaxN || static_cast<int>(grid.size()) != n) return {};
  for (const auto& line : grid) {
    if (static_cast<int>(line.size()) != n) return {};
  }

  uint64_t a0 = 0, a1 = 0, a2 = 0;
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
    out.emplace_back();
    out.back().resize(1);
    out.back()[0] = 0;
    if (snapshotsEnabled()) emitSnapshotCold(out[0], 1);
    return out;
  }
  if (n < 4) return {};

  const bool useD4 = (holeCount == 0 || (minLineFree >= 3 && holeCount * 7 <= n * n));
  if (useD4) {
    if (n == 12) return solveSpecD4<12, 1800>(holeCount, grid);
    if (n == 11) return solveSpecD4<11, 360>(holeCount, grid);
    return solveSmallD4(n, holeCount, grid);
  }

  int rem = n;
  uint32_t rowMask = 0;
  uint32_t colMask = 0;
  uint64_t packed = 0;
  uint64_t d0 = a0, d1 = a1, d2 = a2;

  if (minLineFree == 1) {
    while (rem > 0) {
      if (((d0 + k3FFF) | (d1 + k3FFF) | (d2 + k3FFF)) & k4000) return {};
      const uint64_t u0 = (d0 >> 14) & kOnes;
      const uint64_t u1 = (d1 >> 14) & kOnes;
      const uint64_t u2 = (d2 >> 14) & kOnes;
      const uint64_t y0 = d0 & (d0 - u0);
      const uint64_t y1 = d1 & (d1 - u1);
      const uint64_t y2 = d2 & (d2 - u2);
      const uint64_t f0 = y0 + k3FFF, f1 = y1 + k3FFF, f2 = y2 + k3FFF;
      if ((f0 | f1 | f2) & k4000) {
        const uint64_t o1 = f1 & k4000, o0 = f0 & k4000;
        const uint64_t ow = o1 ? o1 : (o0 ? o0 : (f2 & k4000));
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
      const uint32_t once = (once2 | (once2 >> 16)) & 0xFFFu;
      if ((once | colMask) != full) return {};
      const uint32_t twice = (twice2 | (twice2 >> 16) | (once2 & (once2 >> 16))) & 0xFFFu;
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
      const bool dbg = snapshotsEnabled();
      if (ok0) {
        emitPackedDirect(packed | (static_cast<uint64_t>(c0) << (r0 << 2)) |
                         (static_cast<uint64_t>(c1) << (r1 << 2)), n, dbg, solutions);
      }
      if (ok1) {
        emitPackedDirect(packed | (static_cast<uint64_t>(c1) << (r0 << 2)) |
                         (static_cast<uint64_t>(c0) << (r1 << 2)), n, dbg, solutions);
      }
      return solutions;
    }
  }

  if (minLineFree == 1 || minLineFree < (rem + 1) / 2) {
    if (!hasPerfectMatchingReg(full ^ rowMask, d0, d1, d2)) return {};
  }

  if (n == 12) return solveSpecGen<12, 1800>(rem, rowMask, colMask, d0, d1, d2, packed);
  if (n == 11) return solveSpecGen<11, 360>(rem, rowMask, colMask, d0, d1, d2, packed);
  return solveSmallGen(n, rem, rowMask, colMask, d0, d1, d2, packed);
}
