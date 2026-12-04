#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 20;

bool is_source_free(int n, const uint32_t adj[]) {
    for (int v = 0; v < n; v++) {
        bool hi = false;
        for (int u = 0; u < n; u++) if ((adj[u] >> v) & 1U) { hi = true; break; }
        if (!hi) return false;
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
        for (int v = 0; v < n; v++) if ((adj[v] >> u) & 1U) in_u |= (1U << v);
        if (in_u) K |= two_kings(n, adj, in_u);
    }
    return K;
}

double solve_qlp(int n, const uint32_t adj[], uint32_t K_mask, double diag) {
    int K[MAXN], k = 0;
    for (int x = 0; x < n; x++) if ((K_mask >> x) & 1U) K[k++] = x;
    if (k == 0) return 0.0;
    int ncols = n + k + 1;
    static double tab[MAXN + 1][2 * MAXN + 2];
    static int basis[MAXN + 1];
    for (int j = 0; j < k; j++) {
        int x = K[j];
        for (int i = 0; i < n; i++) {
            if (i == x) tab[j][i] = diag;
            else if ((adj[x] >> i) & 1U) tab[j][i] = 1.0;
            else tab[j][i] = 0.0;
        }
        for (int c = 0; c < k; c++) tab[j][n + c] = (c == j) ? 1.0 : 0.0;
        tab[j][ncols - 1] = 1.0;
        basis[j] = n + j;
    }
    for (int i = 0; i < n; i++) tab[k][i] = -1.0;
    for (int c = n; c < ncols; c++) tab[k][c] = 0.0;

    for (int iter = 0; iter < 500; iter++) {
        int ent = -1;
        for (int c = 0; c < n + k; c++) {
            if (tab[k][c] < -1e-10) { ent = c; break; }
        }
        if (ent == -1) break;
        int lv = -1;
        double best_ratio = 1e100;
        for (int r = 0; r < k; r++) {
            if (tab[r][ent] > 1e-10) {
                double ratio = tab[r][ncols - 1] / tab[r][ent];
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && basis[r] < basis[lv])) {
                    best_ratio = ratio; lv = r;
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
    for (int n : {8, 9, 10, 11, 12, 14, 16}) {
        double best_inf = 1.0;
        uint32_t best_adj[MAXN] = {0};
        uint32_t best_K = 0;
        int restarts = (n <= 12) ? 80 : 40;
        int steps = (n <= 12) ? 2500 : 1500;

        for (int r = 0; r < restarts; r++) {
            uint32_t adj[MAXN] = {0};
            do {
                for (int i = 0; i < n; i++) adj[i] = 0;
                double p = (r % 2 == 0) ? 0.5 : 0.7;
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++)
                        if ((double)rng() / rng.max() < p) adj[i] |= (1U << j);
                        else adj[j] |= (1U << i);
            } while (!is_source_free(n, adj));

            uint32_t K = compute_K_in(n, adj);
            double cur = solve_qlp(n, adj, K, 0.5);
            if (cur < best_inf) { best_inf = cur; best_K = K; memcpy(best_adj, adj, sizeof(adj)); }

            for (int st = 0; st < steps; st++) {
                double temp = 0.02 * pow(0.005, (double)st / steps);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                adj[u] ^= (1U << v); adj[v] ^= (1U << u);
                if (!is_source_free(n, adj)) {
                    adj[u] ^= (1U << v); adj[v] ^= (1U << u);
                    continue;
                }
                uint32_t nK = compute_K_in(n, adj);
                double nxt = solve_qlp(n, adj, nK, 0.5);
                if (nxt < best_inf) { best_inf = nxt; best_K = nK; memcpy(best_adj, adj, sizeof(adj)); }
                if (nxt <= cur || (double)rng() / rng.max() < exp((cur - nxt) / temp)) {
                    cur = nxt; K = nK;
                } else {
                    adj[u] ^= (1U << v); adj[v] ^= (1U << u);
                }
            }
        }
        // Find smallest odd m giving val < 0.5
        int min_m = -1;
        double val_m = 1.0;
        for (int m = 1; m <= 99; m += 2) {
            double vm = solve_qlp(n, best_adj, best_K, (m + 1.0) / (2.0 * m));
            if (vm < 0.5 - 1e-9) { min_m = m; val_m = vm; break; }
        }
        cout << "n0=" << n << " best_val(inf)=" << fixed << setprecision(8) << best_inf
             << " (A5=" << (1.0 - best_inf) << ") |K_in|=" << __builtin_popcount(best_K) << "/" << n
             << " min_m=" << min_m << " val(min_m)=" << val_m << "\n";
        if (min_m > 0 && min_m <= 15) {
            cout << "  adj=[";
            for (int i = 0; i < n; i++) cout << best_adj[i] << (i+1<n?",":"");
            cout << "] K_mask=" << best_K << "\n";
        }
    }
    return 0;
}
