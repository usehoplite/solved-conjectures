#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

struct Digraph {
    int n = 0;
    std::vector<uint32_t> out;
    std::vector<uint32_t> in;

    Digraph() = default;
    explicit Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}

    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    inline bool is_source_free() const {
        for (int i = 0; i < n; ++i)
            if (in[i] == 0) return false;
        return true;
    }
    inline uint32_t all_mask() const {
        return (n == 32) ? ~0u : ((1u << n) - 1u);
    }
    inline uint32_t closed_out(uint32_t S) const {
        uint32_t res = S;
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }
    inline uint32_t dom2(uint32_t S) const {
        uint32_t d1 = closed_out(S);
        uint32_t d2 = d1;
        uint32_t tmp = d1 & ~S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            d2 |= out[u];
        }
        return d2;
    }
    inline bool is_indep(uint32_t S) const {
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            if (out[u] & S) return false;
        }
        return true;
    }
    inline bool is_qk(uint32_t S) const {
        return is_indep(S) && (dom2(S) == all_mask());
    }
    inline bool is_kernel(uint32_t S) const {
        return is_indep(S) && (closed_out(S) == all_mask());
    }

    int alpha() const {
        std::vector<uint32_t> adj(n, 0);
        for (int i = 0; i < n; ++i) adj[i] = (out[i] | in[i]) | (1u << i);
        int best = 0;
        auto dfs = [&](auto&& self, uint32_t cand, int sz) -> void {
            if (sz > best) best = sz;
            if (sz + __builtin_popcount(cand) <= best) return;
            while (cand) {
                int v = __builtin_ctz(cand);
                cand &= cand - 1;
                self(self, cand & ~adj[v], sz + 1);
            }
        };
        dfs(dfs, all_mask(), 0);
        return best;
    }

    std::vector<uint32_t> all_qks(int max_sz = -1) const {
        std::vector<uint32_t> adj(n, 0);
        for (int i = 0; i < n; ++i) adj[i] = (out[i] | in[i]) | (1u << i);
        std::vector<uint32_t> qks;
        uint32_t full = all_mask();
        auto dfs = [&](auto&& self, uint32_t cur, uint32_t cand, int sz) -> void {
            if (cur && dom2(cur) == full) {
                qks.push_back(cur);
            }
            if (max_sz >= 0 && sz >= max_sz) return;
            while (cand) {
                int v = __builtin_ctz(cand);
                cand &= cand - 1;
                self(self, cur | (1u << v), cand & ~adj[v], sz + 1);
            }
        };
        dfs(dfs, 0, full, 0);
        return qks;
    }

    bool has_kernel() const {
        std::vector<uint32_t> adj(n, 0);
        for (int i = 0; i < n; ++i) adj[i] = (out[i] | in[i]) | (1u << i);
        uint32_t full = all_mask();
        bool found = false;
        auto dfs = [&](auto&& self, uint32_t cur, uint32_t cand) -> void {
            if (found) return;
            if (cur && closed_out(cur) == full) {
                found = true;
                return;
            }
            while (cand) {
                int v = __builtin_ctz(cand);
                cand &= cand - 1;
                self(self, cur | (1u << v), cand & ~adj[v]);
                if (found) return;
            }
        };
        dfs(dfs, 0, full);
        return found;
    }

    int count_disjoint_pairs(const std::vector<uint32_t>& qks) const {
        int cnt = 0;
        int m = (int)qks.size();
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j)
                if ((qks[i] & qks[j]) == 0) ++cnt;
        return cnt;
    }

    void print_arcs(std::ostream& os = std::cout) const {
        os << "n=" << n << " arcs=[";
        bool first = true;
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if (has_arc(u, v)) {
                    if (!first) os << ",";
                    first = false;
                    os << "(" << u << "," << v << ")";
                }
            }
        }
        os << "]";
    }
};

inline double solve_fsqk_lp(int m, const std::vector<uint64_t>& cols) {
    int k = (int)cols.size();
    if (k == 0) return 1.0;
    int cols_tot = k + m + 1;
    std::vector<double> T((m + 1) * cols_tot, 0.0);
    auto at = [&](int r, int c) -> double& { return T[r * cols_tot + c]; };
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) {
            if ((cols[j] >> i) & 1ULL) at(i, j) = 1.0;
        }
        at(i, k + i) = 1.0;
        at(i, cols_tot - 1) = 1.0;
    }
    for (int j = 0; j < k; ++j) at(m, j) = -1.0;

    for (int iter = 0; iter < 5000; ++iter) {
        int piv_c = -1;
        double best = -1e-11;
        for (int c = 0; c < k + m; ++c) {
            if (at(m, c) < best) {
                best = at(m, c);
                piv_c = c;
            }
        }
        if (piv_c == -1) break;
        int piv_r = -1;
        double min_ratio = 1e100;
        for (int r = 0; r < m; ++r) {
            double a = at(r, piv_c);
            if (a > 1e-11) {
                double ratio = at(r, cols_tot - 1) / a;
                if (ratio < min_ratio - 1e-12) {
                    min_ratio = ratio;
                    piv_r = r;
                }
            }
        }
        if (piv_r == -1) return 0.0;
        double piv = at(piv_r, piv_c);
        for (int c = 0; c < cols_tot; ++c) at(piv_r, c) /= piv;
        for (int r = 0; r <= m; ++r) {
            if (r == piv_r) continue;
            double f = at(r, piv_c);
            if (std::abs(f) < 1e-14) continue;
            for (int c = 0; c < cols_tot; ++c) at(r, c) -= f * at(piv_r, c);
        }
    }
    double obj = at(m, cols_tot - 1);
    return (obj > 1e-12) ? (1.0 / obj) : 1.0;
}

inline double val_fsqk(const Digraph& D, const std::vector<uint32_t>& qks) {
    std::vector<uint64_t> cols(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) cols[i] = qks[i];
    return solve_fsqk_lp(D.n, cols);
}

inline double val_fsqk_hplus(const Digraph& H, const std::vector<uint32_t>& qks) {
    int n = H.n;
    uint32_t full = H.all_mask();
    std::vector<uint64_t> cols(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        uint32_t Q = qks[i];
        uint32_t not_cov = full & ~H.closed_out(Q);
        cols[i] = (uint64_t)Q | ((uint64_t)not_cov << n);
    }
    return solve_fsqk_lp(2 * n, cols);
}

inline int count_disjoint_pairs_hplus(const Digraph& H, const std::vector<uint32_t>& qks) {
    int n = H.n;
    uint32_t full = H.all_mask();
    std::vector<uint64_t> cols(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) {
        uint32_t Q = qks[i];
        uint32_t not_cov = full & ~H.closed_out(Q);
        cols[i] = (uint64_t)Q | ((uint64_t)not_cov << n);
    }
    int cnt = 0;
    int m = (int)cols.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((cols[i] & cols[j]) == 0) ++cnt;
    return cnt;
}
