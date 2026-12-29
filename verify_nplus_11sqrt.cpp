// Self-contained verification of the recursive marker-extension construction
// `extFamily T r H` proved in NPlusSat11.lean (nplus_sat_11sqrt / nplus_sat_limsup_11).
//
// For any base 3-partition construction T on n0 = m0 + 3 elements (sqPart k 0 with
// m0 = k^2 and |T| = 6k + 8, or rectPart k 0 with m0 = k(k+1) and |T| = 8k + 10),
// any r >= 1, and any N+-saturated N+-free family H on [r] containing {} and [r]:
//   extFamily T r H on n0 + r elements is N+-free, N+-saturated, and has exact size
//     |T| - 6 + 3*(r + 1) + 3*|H|.
//
// This script verifies:
//   - Exhaustive 2^n saturation (uncov = 0) and N+-freeness (free = 1) for:
//       REC_SQ   k = 3, r = 1..5  (n = 13..17)
//       REC_RECT k = 3, r = 1..3  (n = 16..18)
//   - Exact N+-freeness (free = 1) and exact cardinality formula for:
//       REC_SQ   k = 4, r = 1..7  (n = 20..26)
//       REC_RECT k = 4, r = 1..4  (n = 24..27)
//
// Compile & run: clang++ -O3 -std=c++17 verify_nplus_11sqrt.cpp -o verify_nplus_11sqrt && ./verify_nplus_11sqrt
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct BigSet {
    static constexpr int WORDS = 8; // supports families up to 512 sets
    u64 w[WORDS]{};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    BigSet operator&(const BigSet& o) const {
        BigSet r;
        for (int b = 0; b < WORDS; ++b) r.w[b] = w[b] & o.w[b];
        return r;
    }
    bool empty() const {
        u64 acc = 0;
        for (int b = 0; b < WORDS; ++b) acc |= w[b];
        return acc == 0;
    }
    int popcount() const {
        int c = 0;
        for (int b = 0; b < WORDS; ++b) c += __builtin_popcountll(w[b]);
        return c;
    }
    template <typename Fn>
    void for_each(Fn&& fn) const {
        for (int b = 0; b < WORDS; ++b) {
            u64 m = w[b];
            while (m) {
                int idx = __builtin_ctzll(m);
                m &= m - 1;
                fn((b << 6) + idx);
            }
        }
    }
    template <typename Fn>
    void for_each_after(int start, Fn&& fn) const {
        int sb = start >> 6;
        u64 mask = ~0ULL << (start & 63);
        for (int b = sb; b < WORDS; ++b) {
            u64 m = w[b] & (b == sb ? mask : ~0ULL);
            while (m) {
                int idx = __builtin_ctzll(m);
                m &= m - 1;
                fn((b << 6) + idx);
            }
        }
    }
};

struct Family {
    int n = 0;
    std::vector<u64> sets;
    std::vector<BigSet> below, inc;
    void build() {
        int sz = (int)sets.size();
        assert(sz <= BigSet::WORDS * 64);
        below.assign(sz, {});
        inc.assign(sz, {});
        for (int i = 0; i < sz; ++i) {
            u64 xi = sets[i];
            for (int j = 0; j < sz; ++j) {
                if (i == j) continue;
                u64 xj = sets[j];
                if ((xj & xi) == xj) below[i].set(j);
                else if ((xi & xj) != xi) inc[i].set(j);
            }
        }
    }
    bool is_free() const {
        int sz = (int)sets.size();
        for (int iX = 0; iX < sz; ++iX) {
            const BigSet& bX = below[iX];
            if (bX.popcount() < 3) continue;
            bool found = false;
            inc[iX].for_each([&](int iY) {
                if (found) return;
                BigSet c_mask = bX & below[iY];
                if (c_mask.empty()) return;
                BigSet ab_mask = bX & inc[iY];
                if (ab_mask.popcount() < 2) return;
                ab_mask.for_each([&](int ia) {
                    if (found) return;
                    BigSet mb = ab_mask & inc[ia];
                    mb.for_each_after(ia + 1, [&](int ib) {
                        if (found) return;
                        if (!(c_mask & inc[ia] & inc[ib]).empty()) found = true;
                    });
                });
            });
            if (found) return false;
        }
        return true;
    }
    bool contains(u64 x) const {
        return std::binary_search(sets.begin(), sets.end(), x);
    }
    bool creates_nplus(u64 new_x) const {
        int sz = (int)sets.size();
        BigSet b_new, a_new, i_new;
        for (int j = 0; j < sz; ++j) {
            u64 xj = sets[j];
            if (xj == new_x) return true;
            if ((xj & new_x) == xj) b_new.set(j);
            else if ((new_x & xj) == new_x) a_new.set(j);
            else i_new.set(j);
        }
        if (b_new.popcount() >= 3) {
            bool ok = false;
            i_new.for_each([&](int iY) {
                if (ok) return;
                BigSet c_mask = b_new & below[iY];
                if (c_mask.empty()) return;
                BigSet ab_mask = b_new & inc[iY];
                if (ab_mask.popcount() < 2) return;
                ab_mask.for_each([&](int ia) {
                    if (ok) return;
                    BigSet mb = ab_mask & inc[ia];
                    mb.for_each_after(ia + 1, [&](int ib) {
                        if (ok) return;
                        if (!(c_mask & inc[ia] & inc[ib]).empty()) ok = true;
                    });
                });
            });
            if (ok) return true;
        }
        if (!b_new.empty()) {
            bool ok = false;
            i_new.for_each([&](int iX) {
                if (ok) return;
                BigSet c_mask = below[iX] & b_new;
                if (c_mask.empty()) return;
                BigSet ab_mask = below[iX] & i_new;
                if (ab_mask.popcount() < 2) return;
                ab_mask.for_each([&](int ia) {
                    if (ok) return;
                    BigSet mb = ab_mask & inc[ia];
                    mb.for_each_after(ia + 1, [&](int ib) {
                        if (ok) return;
                        if (!(c_mask & inc[ia] & inc[ib]).empty()) ok = true;
                    });
                });
            });
            if (ok) return true;
        }
        if (a_new.popcount() >= 2) {
            bool ok = false;
            a_new.for_each([&](int iX) {
                if (ok) return;
                BigSet mY = a_new & inc[iX];
                mY.for_each([&](int iY) {
                    if (ok) return;
                    BigSet ab_mask = below[iX] & inc[iY] & i_new;
                    if (ab_mask.popcount() < 2) return;
                    ab_mask.for_each([&](int ia) {
                        if (ok) return;
                        BigSet mb = ab_mask & inc[ia];
                        mb.for_each_after(ia + 1, [&](int ib) { ok = true; });
                    });
                });
            });
            if (ok) return true;
        }
        if (!a_new.empty()) {
            bool ok = false;
            a_new.for_each([&](int iX) {
                if (ok) return;
                BigSet mY = inc[iX] & i_new;
                mY.for_each([&](int iY) {
                    if (ok) return;
                    BigSet c_mask = below[iX] & below[iY] & i_new;
                    if (c_mask.empty()) return;
                    BigSet b_mask = below[iX] & inc[iY] & i_new;
                    b_mask.for_each([&](int ib) {
                        if (ok) return;
                        if (!(c_mask & inc[ib]).empty()) ok = true;
                    });
                });
            });
            if (ok) return true;
        }
        return false;
    }
};

// Greedy N+-saturated N+-free family on [r] seeded with {} and [r].
// Always satisfies |H| <= 2^r, {} in H, [r] in H, free=1, uncov=0.
Family greedy_sat(int r) {
    assert(r >= 1 && r <= 7);
    u64 full = (1ULL << r) - 1;
    std::vector<u64> sets = {0, full};
    Family fam;
    fam.n = r;
    fam.sets = sets;
    std::sort(fam.sets.begin(), fam.sets.end());
    fam.build();
    for (u64 x = 1; x < full; ++x) {
        if (!fam.creates_nplus(x)) {
            fam.sets.push_back(x);
            std::sort(fam.sets.begin(), fam.sets.end());
            fam.build();
        }
    }
    assert(fam.is_free());
    assert(fam.contains(0) && fam.contains(full));
    for (u64 x = 0; x <= full; ++x) {
        assert(fam.contains(x) || fam.creates_nplus(x));
    }
    assert(fam.sets.size() <= (1ULL << r));
    return fam;
}

// Build extFamily T r H for base sqPart k 0 (is_rect=false) or rectPart k 0 (is_rect=true).
// Base size |T| = 6k + 8 (sq) or 8k + 10 (rect).
// Extended ground set size n = m0 + 3 + r; extra coordinates E occupy bits [n0, n0 + r).
Family make_ext(int k, bool is_rect, int r, const Family& H, int& out_base_sz) {
    assert(k >= 3 && r >= 1);
    int rows_n = k;
    int cols_n = is_rect ? (k + 1) : k;
    int m0 = rows_n * cols_n;
    int n0 = m0 + 3;
    int n = n0 + r;
    assert(n <= 60);

    u64 fg = (1ULL << m0) - 1;
    u64 fullE = ((1ULL << r) - 1) << n0;
    u64 fullN = ((1ULL << n) - 1);
    u64 w[3] = {1ULL << m0, 1ULL << (m0 + 1), 1ULL << (m0 + 2)};

    std::vector<u64> cols(cols_n, 0), rows(rows_n, 0), diags(k, 0);
    for (int row = 0; row < rows_n; ++row) {
        for (int col = 0; col < cols_n; ++col) {
            u64 bit = 1ULL << (row * cols_n + col);
            cols[col] |= bit;
            rows[row] |= bit;
            diags[(row + col) % k] |= bit;
        }
    }

    std::vector<std::vector<u64>> parts = {cols, rows, diags};
    std::vector<std::vector<std::vector<u64>>> hi_ex(3);
    hi_ex[0].resize(cols_n);
    hi_ex[1].resize(rows_n);
    hi_ex[2].resize(k);
    if (is_rect) {
        // Matches rectPart k 0 in NPlusSat11.lean: re_hi[row] has cell (row, k);
        // de_low[row] has cell (row, k) as a low singleton (E = {}).
        for (int row = 0; row < k; ++row) {
            hi_ex[1][row].push_back(1ULL << (row * (k + 1) + k));
        }
    }
    std::vector<std::vector<std::vector<u64>>> low_ex(3);
    low_ex[0].resize(cols_n);
    low_ex[1].resize(rows_n);
    low_ex[2].resize(k);
    if (is_rect) {
        for (int row = 0; row < k; ++row) {
            low_ex[2][row].push_back(1ULL << (row * (k + 1) + k));
        }
    }

    out_base_sz = is_rect ? (8 * k + 10) : (6 * k + 8);
    std::vector<u64> s;
    s.push_back(0);
    s.push_back(fullN);

    for (int i = 0; i < 3; ++i) {
        u64 ib = w[i];
        u64 nb = w[(i + 1) % 3];
        // lowSet (E = {})
        for (size_t c = 0; c < parts[i].size(); ++c) {
            u64 p = parts[i][c];
            s.push_back(p | ib);
            u64 cur = p;
            for (u64 eb : low_ex[i][c]) {
                cur ^= eb;
                s.push_back(cur | ib);
            }
        }
        // hiSet (E = fullE)
        for (size_t c = 0; c < parts[i].size(); ++c) {
            u64 p = parts[i][c];
            s.push_back(((fg ^ p) | ib | nb) | fullE);
            for (u64 eb : hi_ex[i][c]) {
                s.push_back(((fg ^ p) | eb | ib | nb) | fullE);
            }
        }
        // pairSet i union prefE(t) for t = 0..r
        for (int t = 0; t <= r; ++t) {
            u64 pref = ((1ULL << t) - 1) << n0;
            s.push_back((ib | nb) | pref);
        }
        // topGSet i union (S << n0) for S in H
        for (u64 sh : H.sets) {
            s.push_back((fg | ib) | (sh << n0));
        }
    }

    std::sort(s.begin(), s.end());
    s.erase(std::unique(s.begin(), s.end()), s.end());
    int expected = out_base_sz - 6 + 3 * (r + 1) + 3 * (int)H.sets.size();
    assert((int)s.size() == expected);

    Family fam;
    fam.n = n;
    fam.sets = std::move(s);
    fam.build();
    return fam;
}

static void check_case(const char* label, int k, bool is_rect, int r, bool exhaustive) {
    Family H = greedy_sat(r);
    int base_sz = 0;
    Family fam = make_ext(k, is_rect, r, H, base_sz);
    bool free = fam.is_free();
    assert(free);
    int expected = base_sz - 6 + 3 * (r + 1) + 3 * (int)H.sets.size();
    assert((int)fam.sets.size() == expected);
    if (exhaustive) {
        u32 total = 1U << fam.n;
        int uncov = 0;
        for (u32 x = 0; x < total; ++x) {
            if (!fam.contains(x) && !fam.creates_nplus(x)) {
                ++uncov;
                if (uncov <= 3) std::cout << "  UNCOV x=" << x << "\n";
            }
        }
        std::cout << label << " k=" << k << " r=" << r << " n=" << fam.n
                  << " |H|=" << H.sets.size() << " |F|=" << fam.sets.size()
                  << " free=" << free << " uncov=" << uncov << "\n";
        assert(uncov == 0);
    } else {
        std::cout << label << " k=" << k << " r=" << r << " n=" << fam.n
                  << " |H|=" << H.sets.size() << " |F|=" << fam.sets.size()
                  << " free=" << free << " (uncov not exhaustively checked)\n";
    }
}

int main() {
    for (int r = 1; r <= 5; ++r) check_case("REC_SQ", 3, false, r, true);
    for (int r = 1; r <= 3; ++r) check_case("REC_RECT", 3, true, r, true);
    for (int r = 1; r <= 7; ++r) check_case("REC_SQ", 4, false, r, false);
    for (int r = 1; r <= 4; ++r) check_case("REC_RECT", 4, true, r, false);
    std::cout << "ALL_OK\n";
    return 0;
}
