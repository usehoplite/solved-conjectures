#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using u64 = uint64_t;

struct Digraph {
    int n = 0;
    std::vector<u64> out;
    std::vector<u64> in;

    Digraph() = default;
    explicit Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}

    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v]  |= (1ULL << u);
    }

    void remove_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v]  &= ~(1ULL << u);
    }

    bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1ULL;
    }

    bool source_free() const {
        for (int v = 0; v < n; ++v)
            if (in[v] == 0) return false;
        return true;
    }

    u64 all_mask() const {
        return (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    }

    u64 out_of_set(u64 S) const {
        u64 res = 0, tmp = S;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            res |= out[u];
        }
        return res;
    }

    u64 closed_out(u64 S) const { return S | out_of_set(S); }

    u64 two_out(u64 S) const {
        u64 n1 = out_of_set(S);
        u64 n2 = out_of_set(n1);
        return S | n1 | n2;
    }

    bool is_indep(u64 S) const { return (S & out_of_set(S)) == 0; }
    bool is_qk(u64 S) const { return is_indep(S) && two_out(S) == all_mask(); }
    bool is_kernel(u64 S) const { return is_indep(S) && closed_out(S) == all_mask(); }

    int alpha() const {
        int best = 0;
        std::vector<u64> adj(n, 0);
        for (int u = 0; u < n; ++u) adj[u] = out[u] | in[u] | (1ULL << u);
        auto dfs = [&](auto&& self, u64 avail, int sz) -> void {
            if (sz + __builtin_popcountll(avail) <= best) return;
            if (!avail) { best = std::max(best, sz); return; }
            int u = __builtin_ctzll(avail);
            u64 rest = avail & ~(1ULL << u);
            self(self, rest & ~adj[u], sz + 1);
            self(self, rest, sz);
        };
        dfs(dfs, all_mask(), 0);
        return best;
    }

    bool alpha_le(int k) const {
        std::vector<u64> adj(n, 0);
        for (int u = 0; u < n; ++u) adj[u] = out[u] | in[u] | (1ULL << u);
        bool exceeded = false;
        auto dfs = [&](auto&& self, u64 avail, int sz) -> void {
            if (exceeded) return;
            if (sz > k) { exceeded = true; return; }
            if (sz + __builtin_popcountll(avail) <= k) return;
            if (!avail) return;
            int u = __builtin_ctzll(avail);
            u64 rest = avail & ~(1ULL << u);
            self(self, rest & ~adj[u], sz + 1);
            self(self, rest, sz);
        };
        dfs(dfs, all_mask(), 0);
        return !exceeded;
    }

    std::vector<u64> all_qks(int max_sz = 64) const {
        std::vector<u64> res;
        std::vector<u64> adj(n, 0);
        for (int u = 0; u < n; ++u) adj[u] = out[u] | in[u] | (1ULL << u);
        u64 full = all_mask();
        auto dfs = [&](auto&& self, u64 cur, u64 avail, int sz) -> void {
            if (cur && two_out(cur) == full) res.push_back(cur);
            if (sz == max_sz || !avail) return;
            while (avail) {
                int u = __builtin_ctzll(avail);
                avail &= avail - 1;
                self(self, cur | (1ULL << u), avail & ~adj[u], sz + 1);
            }
        };
        dfs(dfs, 0, full, 0);
        return res;
    }

    std::vector<u64> kernels_induced(u64 M) const {
        std::vector<u64> res;
        std::vector<u64> adj(n, 0);
        for (int u = 0; u < n; ++u) adj[u] = (out[u] | in[u] | (1ULL << u)) & M;
        auto dfs = [&](auto&& self, u64 cur, u64 cov, u64 avail) -> void {
            if (cov == M) { res.push_back(cur); return; }
            u64 uncov = M & ~cov;
            int best_v = -1, best_cnt = 1e9;
            u64 tmp = uncov;
            while (tmp) {
                int v = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                u64 cands = avail & (in[v] | (1ULL << v));
                int cnt = __builtin_popcountll(cands);
                if (cnt == 0) return;
                if (cnt < best_cnt) { best_cnt = cnt; best_v = v; }
            }
            u64 cands = avail & (in[best_v] | (1ULL << best_v));
            while (cands) {
                int u = __builtin_ctzll(cands);
                cands &= cands - 1;
                self(self, cur | (1ULL << u), cov | ((out[u] | (1ULL << u)) & M), avail & ~adj[u]);
                avail &= ~(1ULL << u);
            }
        };
        dfs(dfs, 0, 0, M);
        return res;
    }

    std::string edge_list_str() const {
        std::string s = "[";
        bool first = true;
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (has_arc(u, v)) {
                    if (!first) s += ", ";
                    first = false;
                    s += "(" + std::to_string(u) + "," + std::to_string(v) + ")";
                }
        s += "]";
        return s;
    }
};

inline double solve_fsqk_val(int R, const std::vector<u64>& col_masks) {
    int C = (int)col_masks.size();
    if (C == 0) return 1.0;
    for (u64 m : col_masks) if (m == 0) return 0.0;

    std::vector<std::vector<double>> T(R + 1, std::vector<double>(C + 1, 0.0));
    for (int r = 0; r < R; ++r) {
        for (int c = 0; c < C; ++c)
            if ((col_masks[c] >> r) & 1ULL) T[r][c] = 1.0;
        T[r][C] = 1.0;
    }
    for (int c = 0; c < C; ++c) T[R][c] = -1.0;
    T[R][C] = 0.0;

    std::vector<int> B(R), N(C);
    std::iota(N.begin(), N.end(), 0);
    std::iota(B.begin(), B.end(), C);

    const double EPS = 1e-11;
    for (int iter = 0; iter < 50000; ++iter) {
        int e = -1;
        if (iter < 5000) {
            double best = -EPS;
            for (int j = 0; j < C; ++j)
                if (T[R][j] < best) { best = T[R][j]; e = j; }
        } else {
            int best_id = 1e9;
            for (int j = 0; j < C; ++j)
                if (T[R][j] < -EPS && N[j] < best_id) { best_id = N[j]; e = j; }
        }
        if (e == -1) break;

        int l = -1;
        double best_ratio = 1e300;
        for (int i = 0; i < R; ++i) {
            if (T[i][e] > EPS) {
                double ratio = T[i][C] / T[i][e];
                if (ratio < best_ratio - 1e-13 ||
                    (std::abs(ratio - best_ratio) <= 1e-13 && (l == -1 || B[i] < B[l]))) {
                    best_ratio = ratio;
                    l = i;
                }
            }
        }
        if (l == -1) return 0.0;

        double inv = 1.0 / T[l][e];
        for (int j = 0; j <= C; ++j) T[l][j] *= inv;
        T[l][e] = inv;
        for (int i = 0; i <= R; ++i) {
            if (i == l) continue;
            double factor = T[i][e];
            if (std::abs(factor) < 1e-15) continue;
            T[i][e] = 0.0;
            for (int j = 0; j <= C; ++j) {
                if (j == e) T[i][j] = -factor * inv;
                else T[i][j] -= factor * T[l][j];
            }
        }
        std::swap(B[l], N[e]);
    }
    double obj = T[R][C];
    return (obj > EPS) ? (1.0 / obj) : 1.0;
}

inline double solve_hplus_val(const Digraph& H, const std::vector<u64>& qks) {
    int n = H.n;
    u64 full = H.all_mask();
    std::vector<u64> cols;
    cols.reserve(qks.size());
    for (u64 q : qks) {
        u64 uncov = full & ~H.closed_out(q);
        cols.push_back(q | (uncov << n));
    }
    return solve_fsqk_val(2 * n, cols);
}

inline int count_disjoint_pairs(const std::vector<u64>& sets) {
    int cnt = 0, m = (int)sets.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if ((sets[i] & sets[j]) == 0) ++cnt;
    return cnt;
}
