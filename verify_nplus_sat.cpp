// Verify the combined explicit <= 15.5*sqrt(n-3) + 10 (15k+10 for odd k, 15.5k+10 for even k)
// construction across ALL n = 12..18 exhaustively (every subset of [n]) and FREE for n = 19..60.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct BigSet {
    u64 w[4]{0, 0, 0, 0};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    BigSet operator&(const BigSet& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
    }
    bool empty() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    template <typename Fn>
    void for_each(Fn&& fn) const {
        for (int b = 0; b < 4; ++b) {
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
        for (int b = sb; b < 4; ++b) {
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
    int n;
    std::vector<u64> sets;
    std::vector<BigSet> below, inc;
    void build() {
        int sz = (int)sets.size();
        assert(sz <= 256);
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

Family make_16k10(int n, int& out_k, const char*& out_kind) {
    assert(n >= 12);
    int m = n - 3;
    int k = (int)std::sqrt((double)m);
    while ((k + 1) * (k + 1) <= m) ++k;
    while (k * k > m) --k;
    out_k = k;

    u64 fg = (1ULL << m) - 1;
    u64 fn = (1ULL << n) - 1;
    u64 w0 = 1ULL << m, w1 = 1ULL << (m + 1), w2 = 1ULL << (m + 2);

    std::vector<u64> s = {0, fn};
    auto add_part = [&](const std::vector<u64>& parts,
                        const std::vector<std::vector<u64>>& low_ex,
                        const std::vector<std::vector<u64>>& hi_ex,
                        u64 ib, u64 nb) {
        s.push_back(ib | nb);
        s.push_back(fg | ib);
        for (size_t i = 0; i < parts.size(); ++i) {
            u64 p = parts[i];
            s.push_back(p | ib);
            s.push_back((fg ^ p) | ib | nb);
            u64 cur = p;
            for (u64 eb : low_ex[i]) {
                cur ^= eb;
                s.push_back(cur | ib);
            }
            int dh = (int)hi_ex[i].size();
            for (int mask = 1; mask < (1 << dh); ++mask) {
                u64 u = 0;
                for (int j = 0; j < dh; ++j) if ((mask >> j) & 1) u |= hi_ex[i][j];
                s.push_back((fg ^ p) | u | ib | nb);
            }
        }
    };

    if (m < k * (k + 1)) {
        out_kind = "sq";
        int r = m - k * k;
        std::vector<u64> cols(k, 0), rows(k, 0), diags(k, 0);
        std::vector<std::vector<u64>> ce(k), re(k), de(k);
        for (int row = 0; row < k; ++row)
            for (int col = 0; col < k; ++col) {
                u64 bit = 1ULL << (row * k + col);
                cols[col] |= bit; rows[row] |= bit; diags[(row + col) % k] |= bit;
            }
        for (int t = 0; t < r; ++t) {
            u64 bit = 1ULL << (k * k + t);
            int row = t, col = t, d = (row + col) % k;
            cols[col] |= bit; rows[row] |= bit; diags[d] |= bit;
            ce[col].push_back(bit); re[row].push_back(bit); de[d].push_back(bit);
        }
        add_part(cols, ce, ce, w0, w1);
        add_part(rows, re, re, w1, w2);
        add_part(diags, de, de, w2, w0);
    } else {
        out_kind = "rect";
        int t_extra = m - k * (k + 1);
        assert(0 <= t_extra && t_extra <= k);
        std::vector<u64> cols(k + 1, 0), rows(k, 0), diags(k, 0);
        std::vector<std::vector<u64>> ce(k + 1), re_low(k), re_hi(k), de_low(k), de_hi(k);
        for (int row = 0; row < k; ++row)
            for (int col = 0; col < k + 1; ++col) {
                u64 bit = 1ULL << (row * (k + 1) + col);
                cols[col] |= bit; rows[row] |= bit; diags[(row + col) % k] |= bit;
            }
        for (int row = 0; row < k; ++row) {
            u64 bit_k = 1ULL << (row * (k + 1) + k);
            re_hi[row].push_back(bit_k);
            de_low[row].push_back(bit_k);
        }
        for (int t = 0; t < t_extra; ++t) {
            u64 bit = 1ULL << (k * (k + 1) + t);
            int row = t, col = t, d = (row + col) % k;
            cols[col] |= bit; rows[row] |= bit; diags[d] |= bit;
            ce[col].push_back(bit);
            re_low[row].push_back(bit); re_hi[row].push_back(bit);
            de_low[d].push_back(bit); de_hi[d].push_back(bit);
        }
        add_part(cols, ce, ce, w0, w1);
        add_part(rows, re_low, re_hi, w1, w2);
        add_part(diags, de_low, de_hi, w2, w0);
    }

    std::sort(s.begin(), s.end());
    s.erase(std::unique(s.begin(), s.end()), s.end());
    Family fam;
    fam.n = n;
    fam.sets = std::move(s);
    fam.build();
    return fam;
}

int main() {
    for (int n = 12; n <= 18; ++n) {
        int k; const char* kind;
        Family fam = make_16k10(n, k, kind);
        int bnd = (k % 2 == 1) ? (15 * k + 10) : (15 * k + k / 2 + 10);
        assert((int)fam.sets.size() <= bnd);
        bool free = fam.is_free();
        assert(free);
        int uncov = 0;
        u32 total = 1U << n;
        for (u32 x = 0; x < total; ++x) {
            if (!fam.contains(x) && !fam.creates_nplus(x)) {
                ++uncov;
                if (uncov <= 3) std::cout << "  UNCOV n=" << n << " x=" << x << "\n";
            }
        }
        std::cout << "n=" << n << " k=" << k << " " << kind
                  << " |F|=" << fam.sets.size() << " bnd=" << bnd
                  << " free=" << free << " uncov=" << uncov << "\n";
        assert(uncov == 0);
    }
    for (int n = 19; n <= 60; ++n) {
        int k; const char* kind;
        Family fam = make_16k10(n, k, kind);
        int bnd = (k % 2 == 1) ? (15 * k + 10) : (15 * k + k / 2 + 10);
        assert((int)fam.sets.size() <= bnd);
        bool free = fam.is_free();
        assert(free);
        std::cout << "n=" << n << " k=" << k << " " << kind
                  << " |F|=" << fam.sets.size() << " bnd=" << bnd
                  << " free=" << free << "\n";
    }
    return 0;
}
