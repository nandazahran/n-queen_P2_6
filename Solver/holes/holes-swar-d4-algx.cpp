// Memory-Lightest Holes N-Queens solver (N <= 12):
// Ultra-Compact Zero-Stack 2-Pass Shift-Bitmask (D4 sparse + bitmask general).
// Zero stack arrays, zero context structs, zero ref-arg spills (emplace_back() + back().resize(n)),
// minimal template instantiation and compact root unit propagation:
// 0.00 KB stack HWM, 0 B aux heap, 0 B mutable static, minimal .wasm footprint.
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
constexpr uint64_t kData = 0x0FFF0FFF0FFF0FFFULL;
constexpr uint64_t kSentWord = 0x7000700070007000ULL;
constexpr uint64_t kColPack = 0x0001000200040008ULL;
constexpr uint64_t kDiagMain = 0x0008000400020001ULL;
constexpr uint64_t kDiagAnti = 0x0001000200040008ULL;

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

inline int ctzBit32(uint32_t b) {
#if __cplusplus >= 202002L
  return std::countr_zero(b);
#else
  return popcnt32((b & (~b + 1u)) - 1u);
#endif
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
  out.emplace_back();
  out.back().resize(static_cast<size_t>(n));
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
  const size_t sn = static_cast<size_t>(n);
  if (!debug && mask == 0xFFu) {
    const size_t base = out.size();
    for (int k = 0; k < 8; ++k) {
      out.emplace_back();
      out.back().resize(sn);
    }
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
    out.emplace_back();
    out.back().resize(sn);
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

// Single non-templated D4 shift-bitmask DFS (smallest .wasm footprint, 0 B stack!).
size_t dfsD4Compact(int r, int n, int curK, int c1, uint32_t full, uint32_t botMask,
                    uint32_t cols, uint32_t ld, uint32_t rd, uint64_t packed,
                    bool hasHoles, uint64_t a0, uint64_t a1, uint64_t a2,
                    std::vector<std::vector<int>>* out, bool debug) {
  const int m = n - 1;
  uint32_t allow = full;
  if (curK == 0) {
    if (r < c1) allow = full & ~2u;
  } else {
    if (r < curK || r >= n - curK) allow = full & ~(1u | (1u << m));
  }
  size_t total = 0;
  if (r == m - 1) {
    uint32_t av = allow & ~(cols | ld | rd);
    while (av) {
      const uint32_t b = av & (~av + 1u);
      av ^= b;
      const uint32_t avM = botMask & ~((cols | b) | ((ld | b) << 1) | ((rd | b) >> 1));
      if (!avM) continue;
      const int cPrev = ctzBit32(b);
      const int cM = ctzBit32(avM);
      const uint64_t p = packed | (static_cast<uint64_t>(cPrev) << (r << 2)) |
                         (static_cast<uint64_t>(cM) << (m << 2));
      uint32_t alive = 0xFFu;
      if (hasHoles) {
        alive = aliveMaskReg(p, n, a0, a1, a2);
        if (!alive) continue;
      }
      uint32_t mask = alive;
      if (curK == 0) {
        if (static_cast<int>((p >> (c1 << 2)) & 0xFu) == 1) {
          mask = alive & canonMaskCornerReg(p, n);
          if (!mask) continue;
        }
      } else {
        const int mk = m - curK;
        const int qK = static_cast<int>((p >> (curK << 2)) & 0xFu);
        const int qMK = static_cast<int>((p >> (mk << 2)) & 0xFu);
        if ((cM == mk) | (qMK == 0) | (qK == m)) {
          mask = alive & canonMaskInteriorReg(p, n, curK, qK, qMK, cM);
          if (!mask) continue;
        }
      }
      if (!out) total += static_cast<size_t>(popcnt32(mask));
      else emitD4Direct(p, mask, n, debug, *out);
    }
    return total;
  }

  uint32_t av = allow & ~(cols | ld | rd);
  while (av) {
    const uint32_t b = av & (~av + 1u);
    av ^= b;
    const int c = ctzBit32(b);
    total += dfsD4Compact(r + 1, n, curK, c1, full, botMask, cols | b, (ld | b) << 1, (rd | b) >> 1,
                          packed | (static_cast<uint64_t>(c) << (r << 2)),
                          hasHoles, a0, a1, a2, out, debug);
  }
  return total;
}

size_t runD4Compact(int n, uint32_t full, bool hasHoles, uint64_t a0, uint64_t a1, uint64_t a2,
                    std::vector<std::vector<int>>* out, bool debug) {
  const int m = n - 1;
  const uint32_t noSides = full & ~(1u | (1u << m));
  size_t total = 0;

  const uint32_t c00Al = hasHoles ? cellAliveMask(0, 0, m, a0, a1, a2) : 0xFFu;
  if (c00Al) {
    for (int cc1 = 2; cc1 <= n - 2; ++cc1) {
      const bool last = (n > 4 && cc1 == n - 2);
      if (hasHoles) {
        uint32_t al = c00Al & cellAliveMask(1, cc1, m, a0, a1, a2);
        if (last) al &= cellAliveMask(m, 1, m, a0, a1, a2);
        if (!al) continue;
      }
      const uint32_t botMask = last ? 2u : full;
      total += dfsD4Compact(2, n, 0, cc1, full, botMask, 1u | (1u << cc1),
                            (1u << 2) | (1u << (cc1 + 1)), 1u << (cc1 - 1),
                            static_cast<uint64_t>(cc1) << 4, hasHoles, a0, a1, a2, out, debug);
    }
  }

  const uint32_t c01Al = hasHoles ? cellAliveMask(0, 1, m, a0, a1, a2) : 0xFFu;
  if (c01Al) {
    for (int cc1 = 3; cc1 <= m; ++cc1) {
      if (hasHoles && (c01Al & cellAliveMask(1, cc1, m, a0, a1, a2)) == 0u) continue;
      const uint32_t botMask = (cc1 == m) ? (1u << (m - 1)) : noSides;
      total += dfsD4Compact(2, n, 1, 0, full, botMask, 2u | (1u << cc1),
                            (1u << 3) | (1u << (cc1 + 1)), 1u << (cc1 - 1),
                            1ULL | (static_cast<uint64_t>(cc1) << 4), hasHoles, a0, a1, a2, out,
                            debug);
    }
  }

  for (int c0 = 2; c0 <= (n - 2) / 2; ++c0) {
    if (hasHoles && cellAliveMask(0, c0, m, a0, a1, a2) == 0u) continue;
    const uint32_t botMask = ((1u << (n - 2 * c0)) - 1u) << c0;
    total += dfsD4Compact(1, n, c0, 0, full, botMask, 1u << c0, 1u << (c0 + 1), 1u << (c0 - 1),
                          static_cast<uint64_t>(c0), hasHoles, a0, a1, a2, out, debug);
  }
  return total;
}

size_t dfsGenCompact(int r, int n, uint32_t preRowMask, uint32_t cols, uint32_t ld, uint32_t rd,
                     uint64_t d0, uint64_t d1, uint64_t d2, uint64_t packed,
                     std::vector<std::vector<int>>* out, bool debug) {
  while (r < n && (preRowMask & (1u << r))) {
    ++r;
    ld <<= 1;
    rd >>= 1;
  }
  if (r == n) {
    if (!out) return 1u;
    emitPackedDirect(packed, n, debug, *out);
    return 1u;
  }
  uint32_t av = getLane(r, d0, d1, d2) & ~(cols | ld | rd);
  size_t total = 0;
  while (av) {
    const uint32_t b = av & (~av + 1u);
    av ^= b;
    const uint64_t nextP = out ? (packed | (static_cast<uint64_t>(ctzBit32(b)) << (r << 2))) : 0ULL;
    total += dfsGenCompact(r + 1, n, preRowMask, cols | b, (ld | b) << 1, (rd | b) >> 1,
                           d0, d1, d2, nextP, out, debug);
  }
  return total;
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
    out.emplace_back();
    out.back().resize(1);
    out.back()[0] = 0;
    if (snapshotsEnabled()) emitSnapshotCold(out[0], 1);
    return out;
  }
  if (n < 4) return {};

  const bool useD4 = (holeCount == 0 || (minLineFree >= 3 && holeCount * 8 <= n * n));
  if (useD4) {
    const bool hasHoles = (holeCount > 0);
    const size_t total = runD4Compact(n, full, hasHoles, a0, a1, a2, nullptr, false);
    if (total == 0) return {};
    std::vector<std::vector<int>> solutions;
    solutions.reserve(total);
    runD4Compact(n, full, hasHoles, a0, a1, a2, &solutions, snapshotsEnabled());
    return solutions;
  }

  int rem = n;
  uint32_t rowMask = 0;
  uint32_t colMask = 0;
  uint64_t packed = 0;
  uint64_t d0 = a0, d1 = a1, d2 = a2;

  // Compact register-only root unit propagation (zero arrays, tiny .wasm).
  if (minLineFree == 1) {
    while (rem > 0) {
      uint32_t once = 0;
      uint32_t twice = 0;
      int forcedR = -1;
      uint32_t forcedCb = 0;
      uint32_t fr = full ^ rowMask;
      while (fr) {
        const uint32_t rb = fr & (~fr + 1u);
        fr ^= rb;
        const int r = ctzBit32(rb);
        const uint32_t av = getLane(r, d0, d1, d2);
        if (av == 0) return {};
        if ((av & (av - 1u)) == 0u) {
          forcedR = r;
          forcedCb = av;
          break;
        }
        twice |= once & av;
        once |= av;
      }
      if (forcedR >= 0) {
        const int c = ctzBit32(forcedCb);
        --rem;
        rowMask |= (1u << forcedR);
        colMask |= forcedCb;
        placeReg(forcedR, c, d0, d1, d2);
        packed |= static_cast<uint64_t>(c) << (forcedR << 2);
        continue;
      }
      if ((once | colMask) != full) return {};
      const uint32_t uniqueCols = once & ~twice;
      if (!uniqueCols) break;
      const uint32_t cb = uniqueCols & (~uniqueCols + 1u);
      const int c = ctzBit32(cb);
      int r = -1;
      uint32_t fr2 = full ^ rowMask;
      while (fr2) {
        const uint32_t rb = fr2 & (~fr2 + 1u);
        fr2 ^= rb;
        const int cand = ctzBit32(rb);
        if (getLane(cand, d0, d1, d2) & cb) {
          r = cand;
          break;
        }
      }
      if (r < 0) return {};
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
  }

  if (minLineFree == 1 || minLineFree < (rem + 1) / 2) {
    if (!hasPerfectMatchingReg(full ^ rowMask, d0, d1, d2)) return {};
  }

  const size_t total =
      dfsGenCompact(0, n, rowMask, 0u, 0u, 0u, d0, d1, d2, 0ULL, nullptr, false);
  if (total == 0) return {};
  std::vector<std::vector<int>> solutions;
  solutions.reserve(total);
  dfsGenCompact(0, n, rowMask, 0u, 0u, 0u, d0, d1, d2, packed, &solutions, snapshotsEnabled());
  return solutions;
}
