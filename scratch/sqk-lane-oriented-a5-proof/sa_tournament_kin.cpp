#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 24;

bool is_source_free(int n, const uint32_t adj[]) {
    for (int v = 0; v < n; v++) {
        bool has_in = false;
        for (int u = 0; u < n; u++) {
            if ((adj[u] >> v) & 1U) { has_in = true; break; }
        }
        if (!has_in) return false;
    }
    return true;
}

uint32_t two_kings(int n, const uint32_t adj[], uint32_t mask) {
    uint32_t kings = 0;
    for (int x = 0; x < n; x++) {
        if (!((mask >> x) & 1U)) continue;
        uint32_t out1 = adj[x] & mask;
        uint32_t out2 = out1 | (1U << x);
        uint32_t tmp = out1;
        while (tmp) {
            int y = __builtin_ctz(tmp);
            out2 |= (adj[y] & mask);
            tmp &= tmp - 1;
        }
        if ((out2 & mask) == mask) kings |= (1U << x);
    }
    return kings;
}

uint32_t compute_K_in(int n, const uint32_t adj[]) {
    uint32_t K = 0;
    for (int u = 0; u < n; u++) {
        uint32_t in_u = 0;
        for (int v = 0; v < n; v++) {
            if ((adj[v] >> u) & 1U) in_u |= (1U << v);
        }
        if (in_u) K |= two_kings(n, adj, in_u);
    }
    return K;
}

// Simplex for maximize sum_{i=0..n-1} u_i s.t. sum_i M[i][j] u_i <= 1, u_i >= 0
// returns val = 1 / (sum u_i) = min_w max_{j in K} w(N^+[x_j])
double solve_minimax(int n, const uint32_t adj[], uint32_t K_mask) {
    int K[MAXN], k = 0;
    for (int x = 0; x < n; x++) if ((K_mask >> x) & 1U) K[k++] = x;
    if (k == 0) return 0.0;
    int ncols = n + k + 1;
    static double tab[MAXN + 1][2 * MAXN + 2];
    static int basis[MAXN + 1];
    for (int j = 0; j < k; j++) {
        int x = K[j];
        for (int i = 0; i < n; i++) {
            tab[j][i] = (i == x || ((adj[x] >> i) & 1U)) ? 1.0 : 0.0;
        }
        for (int c = 0; c < k; c++) tab[j][n + c] = (c == j) ? 1.0 : 0.0;
        tab[j][ncols - 1] = 1.0;
        basis[j] = n + j;
    }
    for (int i = 0; i < n; i++) tab[k][i] = -1.0;
    for (int c = n; c < ncols; c++) tab[k][c] = 0.0;

    for (int iter = 0; iter < 400; iter++) {
        int ent = -1;
        double best_neg = -1e-10;
        for (int c = 0; c < n + k; c++) {
            if (tab[k][c] < best_neg) { best_neg = tab[k][c]; ent = c; break; }
        }
        if (ent == -1) break;
        int lv = -1;
        double best_ratio = 1e100;
        for (int r = 0; r < k; r++) {
            if (tab[r][ent] > 1e-10) {
                double ratio = tab[r][ncols - 1] / tab[r][ent];
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[r] < basis[lv])) {
                    best_ratio = ratio;
                    lv = r;
                }
            }
        }
        if (lv == -1) return 0.0;
        double piv = tab[lv][ent];
        for (int c = 0; c < ncols; c++) tab[lv][c] /= piv;
        for (int r = 0; r <= k; r++) {
            if (r != lv && fabs(tab[r][ent]) > 1e-13) {
                double f = tab[r][ent];
                for (int c = 0; c < ncols; c++) tab[r][c] -= f * tab[lv][c];
            }
        }
        basis[lv] = ent;
    }
    double obj = tab[k][ncols - 1];
    return (obj > 1e-12) ? (1.0 / obj) : 1.0;
}

int main() {
    mt19937 rng(20261204);
    for (int n : {7, 8, 9, 10, 11, 12, 13, 15, 17, 19}) {
        double global_best = 1.0;
        uint32_t best_adj[MAXN] = {0};
        uint32_t best_K = 0;
        int restarts = (n <= 13) ? 60 : 25;
        int steps = (n <= 13) ? 2500 : 1200;
        for (int r = 0; r < restarts; r++) {
            uint32_t adj[MAXN] = {0};
            do {
                for (int i = 0; i < n; i++) adj[i] = 0;
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if (rng() & 1) adj[i] |= (1U << j);
                        else adj[j] |= (1U << i);
            } while (!is_source_free(n, adj));

            uint32_t K = compute_K_in(n, adj);
            double cur = solve_minimax(n, adj, K);
            if (cur < global_best) {
                global_best = cur;
                memcpy(best_adj, adj, sizeof(adj));
                best_K = K;
            }
            for (int st = 0; st < steps; st++) {
                double temp = 0.04 * pow(0.01, (double)st / steps);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                // flip edge (u, v)
                adj[u] ^= (1U << v);
                adj[v] ^= (1U << u);
                if (!is_source_free(n, adj)) {
                    adj[u] ^= (1U << v);
                    adj[v] ^= (1U << u);
                    continue;
                }
                uint32_t nK = compute_K_in(n, adj);
                double nxt = solve_minimax(n, adj, nK);
                if (nxt < cur || (double)rng() / rng.max() < exp((cur - nxt) / temp)) {
                    cur = nxt;
                    K = nK;
                    if (cur < global_best) {
                        global_best = cur;
                        memcpy(best_adj, adj, sizeof(adj));
                        best_K = K;
                    }
                } else {
                    adj[u] ^= (1U << v);
                    adj[v] ^= (1U << u);
                }
            }
        }
        cout << "n=" << n << " min_val=" << fixed << setprecision(8) << global_best
             << " (1-val=" << (1.0 - global_best) << ") |K_in|=" << __builtin_popcount(best_K) << "\n";
        if (global_best < 0.500001) {
            cout << "  !!! HIT <= 0.5 at n=" << n << " !!!\n";
            cout << "  K_in mask=" << best_K << " adj=[";
            for (int i = 0; i < n; i++) cout << best_adj[i] << (i + 1 < n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
