#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Solve min_{w in Delta_n} max_{i in [m]} (A w)_i for m x n 0/1 matrix A
double solve_min_max(const vector<vector<double>>& A) {
    int m = (int)A.size();
    if (m == 0) return 0.0;
    int n = (int)A[0].size();
    int R = m, C = n + m;
    vector<vector<double>> tab(R + 1, vector<double>(C + 1, 0.0));
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) tab[i][j] = A[i][j] + 1.0;
        tab[i][n + i] = 1.0;
        tab[i][C] = 1.0;
    }
    for (int j = 0; j < n; j++) tab[R][j] = -1.0;
    vector<int> basis(R);
    for (int i = 0; i < m; i++) basis[i] = n + i;
    for (int iter = 0; iter < 5000; iter++) {
        int enter = -1; double best_rc = -1e-10;
        for (int c = 0; c < C; c++) if (tab[R][c] < best_rc) { best_rc = tab[R][c]; enter = c; }
        if (enter == -1) break;
        int leave = -1; double best_rat = 1e100;
        for (int r = 0; r < R; r++) {
            if (tab[r][enter] > 1e-12) {
                double rat = tab[r][C] / tab[r][enter];
                if (rat < best_rat - 1e-12) { best_rat = rat; leave = r; }
            }
        }
        if (leave == -1) return 0.0;
        double piv = tab[leave][enter];
        for (int c = 0; c <= C; c++) tab[leave][c] /= piv;
        for (int r = 0; r <= R; r++) {
            if (r != leave && fabs(tab[r][enter]) > 1e-14) {
                double f = tab[r][enter];
                for (int c = 0; c <= C; c++) tab[r][c] -= f * tab[leave][c];
            }
        }
        basis[leave] = enter;
    }
    double obj = tab[R][C];
    if (obj <= 1e-12) return 0.0;
    return (1.0 / obj) - 1.0;
}

bool solve_bipartisan(const vector<vector<double>>& M, vector<double>& p_out) {
    int m = (int)M.size();
    if (m == 1) { p_out = {1.0}; return true; }
    int R = m, C = 2 * m;
    vector<vector<double>> tab(R + 1, vector<double>(C + 1, 0.0));
    for (int j = 0; j < m; j++) {
        for (int i = 0; i < m; i++) tab[j][i] = M[j][i] + 2.0;
        tab[j][m + j] = 1.0;
        tab[j][C] = 1.0;
    }
    for (int i = 0; i < m; i++) tab[R][i] = -1.0;
    vector<int> basis(R);
    for (int j = 0; j < m; j++) basis[j] = m + j;
    for (int iter = 0; iter < 5000; iter++) {
        int enter = -1; double best_rc = -1e-10;
        for (int c = 0; c < C; c++) if (tab[R][c] < best_rc) { best_rc = tab[R][c]; enter = c; }
        if (enter == -1) break;
        int leave = -1; double best_rat = 1e100;
        for (int r = 0; r < R; r++) {
            if (tab[r][enter] > 1e-12) {
                double rat = tab[r][C] / tab[r][enter];
                if (rat < best_rat - 1e-12) { best_rat = rat; leave = r; }
            }
        }
        if (leave == -1) return false;
        double piv = tab[leave][enter];
        for (int c = 0; c <= C; c++) tab[leave][c] /= piv;
        for (int r = 0; r <= R; r++) {
            if (r != leave && fabs(tab[r][enter]) > 1e-14) {
                double f = tab[r][enter];
                for (int c = 0; c <= C; c++) tab[r][c] -= f * tab[leave][c];
            }
        }
        basis[leave] = enter;
    }
    p_out.assign(m, 0.0);
    double s = 0.0;
    for (int r = 0; r < R; r++) if (basis[r] < m) { p_out[basis[r]] = max(0.0, tab[r][C]); s += p_out[basis[r]]; }
    if (s <= 1e-12) return false;
    for (int i = 0; i < m; i++) p_out[i] /= s;
    return true;
}

struct Digraph {
    int n;
    uint32_t adj[16];
    uint32_t in_adj[16];
};
inline uint32_t n1_mask(const Digraph& D, uint32_t S) {
    uint32_t out = S, m = S;
    while (m) { int u = __builtin_ctz(m); out |= D.adj[u]; m &= m - 1; }
    return out;
}
inline uint32_t n2_mask(const Digraph& D, uint32_t S) { return n1_mask(D, n1_mask(D, S)); }
void enum_qks(const Digraph& D, uint32_t avail, uint32_t cur, uint32_t full, vector<uint32_t>& out) {
    if (avail == 0) { if (n2_mask(D, cur) == full) out.push_back(cur); return; }
    int u = __builtin_ctz(avail); uint32_t bit = 1u << u;
    enum_qks(D, avail ^ bit, cur, full, out);
    enum_qks(D, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit, full, out);
}
bool alpha_le_2(const Digraph& D) {
    uint32_t sym[16];
    for (int u = 0; u < D.n; u++) sym[u] = D.adj[u] | D.in_adj[u] | (1u << u);
    for (int a = 0; a < D.n; a++)
        for (int b = a + 1; b < D.n; b++) {
            if ((sym[a] >> b) & 1) continue;
            for (int c = b + 1; c < D.n; c++)
                if (!((sym[a] >> c) & 1) && !((sym[b] >> c) & 1)) return false;
        }
    return true;
}

struct EvalRes {
    double val_pv_qks;   // WLQK restricted to QKs intersecting supp(p_v)
    double val_k2_qks;   // WLQK restricted to QKs intersecting supp(p_K2)
    bool all_pv_in_qk;   // Is every u in supp(p_v) contained in SOME QK?
    bool all_k2_in_qk;   // Is every u in supp(p_K2) contained in SOME QK?
};

EvalRes eval_digraph(const Digraph& D) {
    uint32_t full = (1u << D.n) - 1u;
    vector<uint32_t> qks;
    enum_qks(D, full, 0, full, qks);
    uint32_t in_any_qk = 0;
    for (uint32_t Q : qks) in_any_qk |= Q;

    // 1. Vertex Bipartisan M_{uv} = 1_{u->v} - 1_{v->u}
    vector<vector<double>> M(D.n, vector<double>(D.n, 0.0));
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (u != v) M[u][v] = (double)(((D.adj[u] >> v) & 1) - ((D.adj[v] >> u) & 1));
    vector<double> pv;
    if (!solve_bipartisan(M, pv)) pv.assign(D.n, 1.0 / D.n);
    uint32_t supp_pv = 0;
    for (int u = 0; u < D.n; u++) if (pv[u] > 1e-7) supp_pv |= (1u << u);

    // 2. 2-Step Dominance Game K_{uv} = 1_{v in N++[u]} - 1_{u in N++[v]}
    vector<uint32_t> n2u(D.n);
    for (int u = 0; u < D.n; u++) n2u[u] = n2_mask(D, 1u << u);
    vector<vector<double>> K2(D.n, vector<double>(D.n, 0.0));
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if (u != v) K2[u][v] = (double)(((n2u[u] >> v) & 1) - ((n2u[v] >> u) & 1));
    vector<double> pk2;
    if (!solve_bipartisan(K2, pk2)) pk2.assign(D.n, 1.0 / D.n);
    uint32_t supp_k2 = 0;
    for (int u = 0; u < D.n; u++) if (pk2[u] > 1e-7) supp_k2 |= (1u << u);

    vector<vector<double>> A_pv, A_k2;
    for (uint32_t Q : qks) {
        uint32_t n1 = n1_mask(D, Q);
        if (Q & supp_pv) {
            vector<double> row(D.n);
            for (int v = 0; v < D.n; v++) row[v] = ((n1 >> v) & 1) ? 1.0 : 0.0;
            A_pv.push_back(move(row));
        }
        if (Q & supp_k2) {
            vector<double> row(D.n);
            for (int v = 0; v < D.n; v++) row[v] = ((n1 >> v) & 1) ? 1.0 : 0.0;
            A_k2.push_back(move(row));
        }
    }
    return {
        solve_min_max(A_pv),
        solve_min_max(A_k2),
        (supp_pv & ~in_any_qk) == 0,
        (supp_k2 & ~in_any_qk) == 0
    };
}

int main() {
    // Exhaustive n=3, 4 (all alpha<=2)
    for (int n : {3, 4}) {
        int arcs = n * (n - 1);
        double min_pv = 1.0, min_k2 = 1.0;
        int fail_pv_in = 0, fail_k2_in = 0, cnt = 0;
        for (int mask = 0; mask < (1 << arcs); mask++) {
            Digraph D{}; D.n = n;
            int idx = 0;
            for (int u = 0; u < n; u++)
                for (int v = 0; v < n; v++) {
                    if (u == v) continue;
                    if ((mask >> idx) & 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                    idx++;
                }
            if (!alpha_le_2(D)) continue;
            cnt++;
            auto r = eval_digraph(D);
            min_pv = min(min_pv, r.val_pv_qks);
            min_k2 = min(min_k2, r.val_k2_qks);
            if (!r.all_pv_in_qk) fail_pv_in++;
            if (!r.all_k2_in_qk) fail_k2_in++;
        }
        cout << "Exhaustive alpha<=2 n=" << n << " (" << cnt << " digraphs): "
             << "min_pv_qks=" << min_pv << " (in_qk fails=" << fail_pv_in << "), "
             << "min_k2_qks=" << min_k2 << " (in_qk fails=" << fail_k2_in << ")\n";
    }

    // Exhaustive oriented n=5 (all alpha<=2)
    {
        int n = 5;
        double min_pv = 1.0, min_k2 = 1.0;
        int fail_pv_in = 0, fail_k2_in = 0, cnt = 0;
        Digraph bad_pv{}, bad_k2{};
        for (int code = 0; code < 59049; code++) {
            Digraph D{}; D.n = n;
            int tmp = code;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    int st = tmp % 3; tmp /= 3;
                    if (st == 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                    else if (st == 2) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                }
            if (!alpha_le_2(D)) continue;
            cnt++;
            auto r = eval_digraph(D);
            if (r.val_pv_qks < min_pv - 1e-9) { min_pv = r.val_pv_qks; bad_pv = D; }
            if (r.val_k2_qks < min_k2 - 1e-9) { min_k2 = r.val_k2_qks; bad_k2 = D; }
            if (!r.all_pv_in_qk) fail_pv_in++;
            if (!r.all_k2_in_qk) fail_k2_in++;
        }
        cout << "Exhaustive ori alpha<=2 n=5 (" << cnt << " digraphs): "
             << "min_pv_qks=" << min_pv << " (in_qk fails=" << fail_pv_in << "), "
             << "min_k2_qks=" << min_k2 << " (in_qk fails=" << fail_k2_in << ")\n";
    }

    // Random + SA on alpha<=2 n=6..9 (oriented & digons)
    mt19937 rng(2026);
    double min_pv = 1.0, min_k2 = 1.0;
    int fail_pv_in = 0, fail_k2_in = 0, cnt = 0;
    Digraph worst_pv{}, worst_k2{};
    for (int n : {6, 7, 8, 9}) {
        for (int r = 0; r < 60; r++) {
            Digraph D{}; D.n = n;
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++) {
                    int c = rng() % 10;
                    if (c < 4) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                    else if (c < 8) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                    else if (c == 9) {
                        D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                        D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v);
                    }
                }
            if (!alpha_le_2(D)) continue;
            auto cur = eval_digraph(D);
            cnt++;
            if (cur.val_pv_qks < min_pv - 1e-9) { min_pv = cur.val_pv_qks; worst_pv = D; }
            if (cur.val_k2_qks < min_k2 - 1e-9) { min_k2 = cur.val_k2_qks; worst_k2 = D; }
            if (!cur.all_pv_in_qk) fail_pv_in++;
            if (!cur.all_k2_in_qk) fail_k2_in++;
            for (int step = 0; step < 80; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                D2.adj[u] ^= (1u << v); D2.in_adj[v] ^= (1u << u);
                if (!alpha_le_2(D2)) continue;
                auto res = eval_digraph(D2);
                cnt++;
                if (res.val_pv_qks <= cur.val_pv_qks + 0.02) { D = D2; cur = res; }
                if (res.val_pv_qks < min_pv - 1e-9) { min_pv = res.val_pv_qks; worst_pv = D2; }
                if (res.val_k2_qks < min_k2 - 1e-9) { min_k2 = res.val_k2_qks; worst_k2 = D2; }
                if (!res.all_pv_in_qk) fail_pv_in++;
                if (!res.all_k2_in_qk) fail_k2_in++;
            }
        }
    }
    cout << "SA alpha<=2 n=6..9 (" << cnt << " evals): "
         << "min_pv_qks=" << min_pv << " (in_qk fails=" << fail_pv_in << "), "
         << "min_k2_qks=" << min_k2 << " (in_qk fails=" << fail_k2_in << ")\n";
    if (min_pv < 0.5 - 1e-6) {
        cout << "  worst_pv (n=" << worst_pv.n << ") adj=[";
        for (int u = 0; u < worst_pv.n; u++) cout << worst_pv.adj[u] << (u + 1 < worst_pv.n ? "," : "");
        cout << "]\n";
    }
    if (min_k2 < 0.5 - 1e-6) {
        cout << "  worst_k2 (n=" << worst_k2.n << ") adj=[";
        for (int u = 0; u < worst_k2.n; u++) cout << worst_k2.adj[u] << (u + 1 < worst_k2.n ? "," : "");
        cout << "]\n";
    }
    return 0;
}
