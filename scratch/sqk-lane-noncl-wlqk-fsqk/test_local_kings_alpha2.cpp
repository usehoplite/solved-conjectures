#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Solve min_{w in Delta_n} max_{i in [m]} (A w)_i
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

double eval_local_kings(const Digraph& D, int& num_lk_out) {
    uint32_t full = (1u << D.n) - 1u;
    vector<vector<double>> A;
    num_lk_out = 0;
    for (int u = 0; u < D.n; u++) {
        uint32_t n2 = n2_mask(D, 1u << u);
        if ((D.in_adj[u] & ~n2) == 0) {
            num_lk_out++;
            uint32_t n1 = D.adj[u] | (1u << u);
            uint32_t Iu = full & ~(n1 | D.in_adj[u]);
            vector<double> row(D.n, 0.0);
            for (int v = 0; v < D.n; v++) {
                if ((n1 >> v) & 1) row[v] = 1.0;
                else if ((Iu >> v) & 1) row[v] = 0.5;
            }
            A.push_back(move(row));
        }
    }
    if (A.empty()) return 0.0;
    return solve_min_max(A);
}

int main() {
    for (int n : {3, 4}) {
        int arcs = n * (n - 1);
        double min_v = 1.0;
        int empty_lk = 0, fails = 0, cnt = 0;
        Digraph worstD{};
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
            int nlk = 0;
            double v = eval_local_kings(D, nlk);
            if (nlk == 0) empty_lk++;
            if (v < min_v - 1e-9) { min_v = v; worstD = D; }
            if (v < 0.5 - 1e-6) fails++;
        }
        cout << "Exhaustive alpha<=2 n=" << n << " (" << cnt << "): min_val=" << min_v
             << ", empty_LK=" << empty_lk << ", fails=" << fails << "\n";
    }
    {
        int n = 5;
        double min_v = 1.0;
        int empty_lk = 0, fails = 0, cnt = 0;
        Digraph worstD{};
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
            int nlk = 0;
            double v = eval_local_kings(D, nlk);
            if (nlk == 0) empty_lk++;
            if (v < min_v - 1e-9) { min_v = v; worstD = D; }
            if (v < 0.5 - 1e-6) fails++;
        }
        cout << "Exhaustive ori alpha<=2 n=5 (" << cnt << "): min_val=" << min_v
             << ", empty_LK=" << empty_lk << ", fails=" << fails << "\n";
        if (fails > 0) {
            cout << "  worst ori n=5 adj=[";
            for (int u = 0; u < n; u++) cout << worstD.adj[u] << (u + 1 < n ? "," : "");
            cout << "]\n";
        }
    }
    // SA n=6..10
    mt19937 rng(1337);
    double min_v = 1.0;
    int empty_lk = 0, fails = 0, cnt = 0;
    Digraph worstD{};
    for (int n : {6, 7, 8, 9, 10}) {
        for (int r = 0; r < 100; r++) {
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
            int nlk = 0;
            double cur = eval_local_kings(D, nlk);
            cnt++;
            if (nlk == 0) empty_lk++;
            if (cur < min_v - 1e-9) { min_v = cur; worstD = D; }
            if (cur < 0.5 - 1e-6) fails++;
            for (int step = 0; step < 120; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                Digraph D2 = D;
                D2.adj[u] ^= (1u << v); D2.in_adj[v] ^= (1u << u);
                if (!alpha_le_2(D2)) continue;
                int nlk2 = 0;
                double val = eval_local_kings(D2, nlk2);
                cnt++;
                if (nlk2 == 0) empty_lk++;
                double temp = 0.03 * (1.0 - (double)step / 120.0) + 0.001;
                if (val <= cur || exp((cur - val) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = D2; cur = val;
                }
                if (val < min_v - 1e-9) { min_v = val; worstD = D2; }
                if (val < 0.5 - 1e-6) fails++;
            }
        }
    }
    cout << "SA alpha<=2 n=6..10 (" << cnt << " evals): min_val=" << min_v
         << ", empty_LK=" << empty_lk << ", fails=" << fails << "\n";
    if (fails > 0) {
        cout << "  worst SA (n=" << worstD.n << ") adj=[";
        for (int u = 0; u < worstD.n; u++) cout << worstD.adj[u] << (u + 1 < worstD.n ? "," : "");
        cout << "]\n";
    }
    return 0;
}
