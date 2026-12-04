#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

struct Digraph {
    int n = 0;
    uint32_t out[32] = {0};
    uint32_t in[32] = {0};

    Digraph() = default;
    explicit Digraph(int n_) : n(n_) {
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }

    void remove_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }

    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }

    bool is_source_free() const {
        for (int v = 0; v < n; ++v)
            if (in[v] == 0) return false;
        return true;
    }

    uint32_t closed_out(uint32_t S) const {
        uint32_t r = S;
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            r |= out[u];
        }
        return r;
    }

    uint32_t two_dom(uint32_t S) const {
        uint32_t d1 = closed_out(S);
        return closed_out(d1);
    }

    bool is_indep(uint32_t S) const {
        uint32_t m = S;
        while (m) {
            int u = __builtin_ctz(m);
            m &= m - 1;
            if (out[u] & S) return false;
        }
        return true;
    }

    bool is_qk(uint32_t S) const {
        uint32_t full = (n == 32) ? ~0u : ((1u << n) - 1u);
        return is_indep(S) && (two_dom(S) == full);
    }

    int alpha() const {
        int best = 0;
        uint32_t full = (1u << n) - 1u;
        auto dfs = [&](auto&& self, uint32_t avail, int sz) -> void {
            if (sz + __builtin_popcount(avail) <= best) return;
            if (!avail) {
                best = std::max(best, sz);
                return;
            }
            int u = __builtin_ctz(avail);
            uint32_t next_avail = avail & ~(1u << u) & ~out[u] & ~in[u];
            self(self, next_avail, sz + 1);
            self(self, avail & ~(1u << u), sz);
        };
        dfs(dfs, full, 0);
        return best;
    }
};

inline std::vector<uint32_t> enumerate_all_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    uint32_t reach2[32];
    for (int u = 0; u < n; ++u) reach2[u] = D.two_dom(1u << u);
    uint32_t suf_reach[33] = {0};
    for (int i = n - 1; i >= 0; --i) suf_reach[i] = suf_reach[i + 1] | reach2[i];

    std::vector<uint32_t> qks;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbidden, uint32_t dom) -> void {
        if (dom == full) {
            qks.push_back(cur);
        }
        if (idx == n) return;
        if ((dom | suf_reach[idx]) != full) return;
        if (!((forbidden >> idx) & 1u)) {
            self(self, idx + 1, cur | (1u << idx),
                 forbidden | D.out[idx] | D.in[idx] | (1u << idx),
                 dom | reach2[idx]);
        }
        self(self, idx + 1, cur, forbidden, dom);
    };
    dfs(dfs, 0, 0, 0, 0);
    return qks;
}

inline std::vector<uint32_t> filter_minimal(std::vector<uint32_t> sets) {
    std::sort(sets.begin(), sets.end(), [](uint32_t a, uint32_t b) {
        int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
        if (pa != pb) return pa < pb;
        return a < b;
    });
    sets.erase(std::unique(sets.begin(), sets.end()), sets.end());
    std::vector<uint32_t> res;
    for (uint32_t s : sets) {
        bool dominated = false;
        for (uint32_t r : res) {
            if ((r & s) == r) {
                dominated = true;
                break;
            }
        }
        if (!dominated) res.push_back(s);
    }
    return res;
}

inline std::vector<uint32_t> enumerate_minimal_qks(const Digraph& D) {
    int n = D.n;
    uint32_t full = (1u << n) - 1u;
    uint32_t reach2[32];
    for (int u = 0; u < n; ++u) reach2[u] = D.two_dom(1u << u);
    uint32_t suf_reach[33] = {0};
    for (int i = n - 1; i >= 0; --i) suf_reach[i] = suf_reach[i + 1] | reach2[i];

    std::vector<uint32_t> qks;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbidden, uint32_t dom) -> void {
        if (dom == full) {
            qks.push_back(cur);
            return;
        }
        if (idx == n) return;
        if ((dom | suf_reach[idx]) != full) return;
        if (!((forbidden >> idx) & 1u)) {
            self(self, idx + 1, cur | (1u << idx),
                 forbidden | D.out[idx] | D.in[idx] | (1u << idx),
                 dom | reach2[idx]);
        }
        self(self, idx + 1, cur, forbidden, dom);
    };
    dfs(dfs, 0, 0, 0, 0);
    return filter_minimal(std::move(qks));
}

inline std::vector<uint32_t> enumerate_kernels_on(const Digraph& D, uint32_t sub) {
    std::vector<int> verts;
    for (int i = 0; i < D.n; ++i)
        if ((sub >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    std::vector<uint32_t> reach1(k);
    for (int i = 0; i < k; ++i) reach1[i] = (D.out[verts[i]] | (1u << verts[i])) & sub;
    std::vector<uint32_t> suf(k + 1, 0);
    for (int i = k - 1; i >= 0; --i) suf[i] = suf[i + 1] | reach1[i];

    std::vector<uint32_t> res;
    auto dfs = [&](auto&& self, int idx, uint32_t cur, uint32_t forbidden, uint32_t dom) -> void {
        if (dom == sub) {
            res.push_back(cur);
            return;
        }
        if (idx == k) return;
        if ((dom | suf[idx]) != sub) return;
        int u = verts[idx];
        if (!((forbidden >> u) & 1u)) {
            self(self, idx + 1, cur | (1u << u),
                 forbidden | D.out[u] | D.in[u] | (1u << u),
                 dom | reach1[idx]);
        }
        self(self, idx + 1, cur, forbidden, dom);
    };
    dfs(dfs, 0, 0, 0, 0);
    return res;
}

inline bool has_disjoint_pair(const std::vector<uint32_t>& fam) {
    int m = (int)fam.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((fam[i] & fam[j]) == 0) return true;
    return false;
}

inline int count_disjoint_pairs(const std::vector<uint32_t>& fam) {
    int m = (int)fam.size();
    int cnt = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((fam[i] & fam[j]) == 0) ++cnt;
    return cnt;
}

inline double compute_val_fsqk(int n, const std::vector<uint32_t>& fam) {
    if (fam.empty()) return 1.0;
    for (uint32_t s : fam)
        if (s == 0) return 0.0;

    int m = (int)fam.size();
    int cols = m + n;
    std::vector<double> tab((n + 1) * (cols + 1), 0.0);
    auto at = [&](int r, int c) -> double& { return tab[r * (cols + 1) + c]; };

    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) {
            if ((fam[j] >> i) & 1u) at(i, j) = 1.0;
        }
        at(i, m + i) = 1.0;
        at(i, cols) = 1.0;
    }
    for (int j = 0; j < m; ++j) at(n, j) = -1.0;

    std::vector<int> basis(n);
    for (int i = 0; i < n; ++i) basis[i] = m + i;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 20000; ++iter) {
        int enter = -1;
        if (iter < 500) {
            double best = -EPS;
            for (int c = 0; c < cols; ++c) {
                double v = at(n, c);
                if (v < best) {
                    best = v;
                    enter = c;
                }
            }
        } else {
            for (int c = 0; c < cols; ++c) {
                if (at(n, c) < -EPS) {
                    enter = c;
                    break;
                }
            }
        }
        if (enter == -1) break;

        int leave = -1;
        double best_ratio = 1e100;
        for (int r = 0; r < n; ++r) {
            double a = at(r, enter);
            if (a > EPS) {
                double ratio = at(r, cols) / a;
                if (ratio < best_ratio - 1e-12 ||
                    (std::abs(ratio - best_ratio) <= 1e-12 && (leave == -1 || basis[r] < basis[leave]))) {
                    best_ratio = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) return 0.0;

        double piv = at(leave, enter);
        double inv = 1.0 / piv;
        for (int c = 0; c <= cols; ++c) at(leave, c) *= inv;
        at(leave, enter) = 1.0;
        for (int r = 0; r <= n; ++r) {
            if (r == leave) continue;
            double factor = at(r, enter);
            if (std::abs(factor) < 1e-15) continue;
            double* row_r = &tab[r * (cols + 1)];
            const double* row_l = &tab[leave * (cols + 1)];
            for (int c = 0; c <= cols; ++c) row_r[c] -= factor * row_l[c];
            row_r[enter] = 0.0;
        }
        basis[leave] = enter;
    }

    double opt = at(n, cols);
    if (opt <= EPS) return 1.0;
    return 1.0 / opt;
}

inline std::vector<uint32_t> lift_to_H_plus(const Digraph& H, const std::vector<uint32_t>& fam_H) {
    int n = H.n;
    assert(2 * n <= 32);
    uint32_t full = (1u << n) - 1u;
    std::vector<uint32_t> lifted;
    lifted.reserve(fam_H.size());
    for (uint32_t S : fam_H) {
        uint32_t cov = H.closed_out(S);
        uint32_t leaves = (~cov) & full;
        uint32_t Q = S | (leaves << n);
        lifted.push_back(Q);
    }
    return filter_minimal(std::move(lifted));
}

inline double compute_val_fsqk_H_plus(const Digraph& H, const std::vector<uint32_t>& fam_H) {
    auto lifted = lift_to_H_plus(H, fam_H);
    return compute_val_fsqk(2 * H.n, lifted);
}

inline void print_digraph(const Digraph& D) {
    std::cout << "n=" << D.n << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) {
                if (!first) std::cout << ",";
                std::cout << "(" << u << "," << v << ")";
                first = false;
            }
        }
    }
    std::cout << "]\n";
}
