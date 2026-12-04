#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_adj, in_adj;
    Digraph(int n_ = 0) : n(n_), out_adj(n_, 0), in_adj(n_, 0) {}
    void add_arc(int u, int v) { if (u == v) return; out_adj[u] |= (1ULL << v); in_adj[v] |= (1ULL << u); }
    void del_arc(int u, int v) { out_adj[u] &= ~(1ULL << v); in_adj[v] &= ~(1ULL << u); }
    bool has_arc(int u, int v) const { return (out_adj[u] >> v) & 1ULL; }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in_adj[v] == 0) return false;
        return true;
    }
    uint64_t Nplus_closed(uint64_t S) const {
        uint64_t res = S, tmp = S;
        while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; res |= out_adj[u]; }
        return res;
    }
    uint64_t Npp_closed(uint64_t S) const { return Nplus_closed(Nplus_closed(S)); }
    vector<uint64_t> all_qks(int limit = 400) const {
        uint64_t full = (1ULL << n) - 1;
        vector<uint64_t> undir(n, 0);
        for (int u = 0; u < n; ++u) undir[u] = out_adj[u] | in_adj[u];
        vector<uint64_t> qks;
        bool ov = false;
        function<void(int, uint64_t, uint64_t)> dfs = [&](int idx, uint64_t cur, uint64_t forb) {
            if (ov) return;
            if (idx == n) {
                if (cur != 0 && Npp_closed(cur) == full) {
                    qks.push_back(cur);
                    if ((int)qks.size() > limit) ov = true;
                }
                return;
            }
            if (!(forb & (1ULL << idx))) dfs(idx + 1, cur | (1ULL << idx), forb | undir[idx]);
            dfs(idx + 1, cur, forb);
        };
        dfs(0, 0, 0);
        return ov ? vector<uint64_t>{} : qks;
    }
};

struct ScarfResult { bool ok; double sum_x; bool verified; };

ScarfResult run_scarf(int m, const vector<uint64_t>& qks, const vector<vector<int>>& pref_rank, int max_pivots = 50000) {
    int N = (int)qks.size();
    if (N == 0) return {false, 0.0, false};
    int total_cols = m + N;
    vector<int> B(m);
    vector<char> in_B(total_cols, 0);
    for (int i = 0; i < m; ++i) { B[i] = i; in_B[i] = 1; }
    vector<vector<double>> Binv(m, vector<double>(m, 0.0));
    for (int i = 0; i < m; ++i) Binv[i][i] = 1.0;
    vector<int> O(m);
    vector<char> in_O(total_cols, 0);
    for (int i = 1; i < m; ++i) { O[i] = i; in_O[i] = 1; }
    int j_star = -1, best_val = -1;
    for (int j = 0; j < total_cols; ++j) if (!in_O[j] && pref_rank[0][j] > best_val) { best_val = pref_rank[0][j]; j_star = j; }
    O[0] = j_star; in_O[j_star] = 1;
    vector<int> row_min_col(m);
    for (int i = 0; i < m; ++i) {
        int best_k = O[0];
        for (int t = 1; t < m; ++t) if (pref_rank[i][O[t]] < pref_rank[i][best_k]) best_k = O[t];
        row_min_col[i] = best_k;
    }
    int enter_col = j_star, pivots = 0;
    const double EPS = 1e-11;
    while (pivots < max_pivots) {
        pivots++;
        vector<double> d(m, 0.0);
        if (enter_col < m) for (int i = 0; i < m; ++i) d[i] = Binv[i][enter_col];
        else {
            uint64_t tmp = qks[enter_col - m];
            while (tmp) { int r = __builtin_ctzll(tmp); tmp &= tmp - 1; for (int i = 0; i < m; ++i) d[i] += Binv[i][r]; }
        }
        vector<double> xB(m, 0.0);
        for (int i = 0; i < m; ++i) { double s = 0; for (int c = 0; c < m; ++c) s += Binv[i][c]; xB[i] = s; }
        int leave_pos = -1;
        for (int i = 0; i < m; ++i) {
            if (d[i] <= EPS) continue;
            if (leave_pos == -1) leave_pos = i;
            else {
                double r1 = xB[i] / d[i], r2 = xB[leave_pos] / d[leave_pos];
                if (r1 < r2 - 1e-11) leave_pos = i;
                else if (fabs(r1 - r2) <= 1e-11) {
                    for (int c = 0; c < m; ++c) {
                        double t1 = Binv[i][c] / d[i], t2 = Binv[leave_pos][c] / d[leave_pos];
                        if (fabs(t1 - t2) > 1e-11) { if (t1 < t2) leave_pos = i; break; }
                    }
                }
            }
        }
        if (leave_pos == -1) return {false, 0.0, false};
        int leave_col = B[leave_pos];
        B[leave_pos] = enter_col; in_B[leave_col] = 0; in_B[enter_col] = 1;
        double piv = d[leave_pos];
        for (int c = 0; c < m; ++c) Binv[leave_pos][c] /= piv;
        for (int i = 0; i < m; ++i) {
            if (i == leave_pos) continue;
            double f = d[i]; if (fabs(f) < 1e-15) continue;
            for (int c = 0; c < m; ++c) Binv[i][c] -= f * Binv[leave_pos][c];
        }
        if (!in_O[leave_col]) break;
        in_O[leave_col] = 0;
        int pos_in_O = -1; for (int t = 0; t < m; ++t) if (O[t] == leave_col) { pos_in_O = t; break; }
        int i_r = -1; for (int i = 0; i < m; ++i) if (row_min_col[i] == leave_col) { i_r = i; break; }
        int u = -1, best_u = INT_MAX;
        for (int t = 0; t < m; ++t) if (t != pos_in_O && pref_rank[i_r][O[t]] < best_u) { best_u = pref_rank[i_r][O[t]]; u = O[t]; }
        int i_u = -1; for (int i = 0; i < m; ++i) if (i != i_r && row_min_col[i] == u) { i_u = i; break; }
        vector<int> min_excl(m);
        for (int i = 0; i < m; ++i) min_excl[i] = (i == i_r) ? pref_rank[i][u] : pref_rank[i][row_min_col[i]];
        int j_new = -1, best_iu = -1;
        for (int j = 0; j < total_cols; ++j) {
            if (in_O[j] || j == leave_col || pref_rank[i_u][j] <= best_iu) continue;
            bool ok_j = true;
            for (int i = 0; i < m; ++i) if (i != i_u && pref_rank[i][j] <= min_excl[i]) { ok_j = false; break; }
            if (ok_j) { best_iu = pref_rank[i_u][j]; j_new = j; }
        }
        if (j_new == -1) return {false, 0.0, false};
        O[pos_in_O] = j_new; in_O[j_new] = 1; row_min_col[i_r] = u; row_min_col[i_u] = j_new;
        if (in_B[j_new]) break;
        enter_col = j_new;
    }
    if (pivots >= max_pivots) return {false, 0.0, false};
    double sum_x = 0.0;
    for (int i = 0; i < m; ++i) {
        if (B[i] >= m) {
            double s = 0; for (int c = 0; c < m; ++c) s += Binv[i][c];
            if (s > 1e-9) sum_x += s;
        }
    }
    return {true, sum_x, true};
}

vector<int> shifted_vec(uint64_t mask, int v, int n) {
    vector<int> res;
    uint64_t tmp = mask & ~(1ULL << v);
    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; res.push_back((u - v + n) % n); }
    sort(res.begin(), res.end());
    return res;
}

vector<vector<int>> build_pref_p2a(int n, const vector<uint64_t>& qks) {
    int N = (int)qks.size(), total_cols = n + N;
    vector<vector<int>> pref(n, vector<int>(total_cols, 0));
    for (int v = 0; v < n; ++v) {
        vector<int> cont, notc;
        vector<vector<int>> svec(N);
        for (int q = 0; q < N; ++q) {
            if (qks[q] & (1ULL << v)) { cont.push_back(q); svec[q] = shifted_vec(qks[q], v, n); }
            else notc.push_back(q);
        }
        sort(cont.begin(), cont.end(), [&](int q1, int q2) { return svec[q1] > svec[q2]; });
        pref[v][v] = 0;
        for (int i = 0; i < (int)cont.size(); ++i) pref[v][n + cont[i]] = i + 1;
        for (int i = 0; i < (int)notc.size(); ++i) pref[v][n + notc[i]] = N + 1 + i;
        int sc = 0;
        for (int k = 0; k < n; ++k) if (k != v) pref[v][k] = 2 * N + 1 + (sc++);
    }
    return pref;
}

int main() {
    mt19937 rng(20261204);
    cout << "=== Search smallest counterexample to P2a_cyclic_lex_asc (oriented sf, n=5..8) ===\n";
    for (int n : {5, 6, 7, 8}) {
        bool found = false;
        for (int t = 0; t < 3000 && !found; ++t) {
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    int r = rng() % 3;
                    if (r == 0) D.add_arc(u, v);
                    else if (r == 1) D.add_arc(v, u);
                }
            if (!D.is_source_free()) continue;
            auto qks = D.all_qks(300);
            if (qks.empty()) continue;
            auto pref = build_pref_p2a(n, qks);
            auto res = run_scarf(n, qks, pref);
            if (res.ok && res.sum_x < 2.0 - 1e-6) {
                found = true;
                cout << "  FOUND P2a FAIL at n=" << n << ": sum_x=" << res.sum_x << " |QKs|=" << qks.size() << "\n  Arcs: ";
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (D.has_arc(u, v)) cout << "(" << u << "," << v << ") ";
                cout << "\n";
            }
        }
        if (!found) cout << "  n=" << n << ": 0 fails in 3000 random trials\n";
    }
    return 0;
}
