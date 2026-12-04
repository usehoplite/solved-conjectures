#include <bits/stdc++.h>
using namespace std;

static const int MAXN = 24;

bool is_source_free(int n, const uint32_t adj[]) {
    for (int v = 0; v < n; v++) {
        bool has_in = false;
        for (int u = 0; u < n; u++)
            if ((adj[u] >> v) & 1U) { has_in = true; break; }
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
        for (int v = 0; v < n; v++)
            if ((adj[v] >> u) & 1U) in_u |= (1U << v);
        if (in_u) K |= two_kings(n, adj, in_u);
    }
    return K;
}

double solve_minimax(int n, const uint32_t adj[], uint32_t K_mask) {
    int K[MAXN], k = 0;
    for (int x = 0; x < n; x++) if ((K_mask >> x) & 1U) K[k++] = x;
    if (k == 0) return 0.0;
    int ncols = n + k + 1;
    static double tab[MAXN + 1][2 * MAXN + 2];
    static int basis[MAXN + 1];
    for (int j = 0; j < k; j++) {
        int x = K[j];
        for (int i = 0; i < n; i++)
            tab[j][i] = (i == x || ((adj[x] >> i) & 1U)) ? 1.0 : 0.0;
        for (int c = 0; c < k; c++) tab[j][n + c] = (c == j) ? 1.0 : 0.0;
        tab[j][ncols - 1] = 1.0;
        basis[j] = n + j;
    }
    for (int i = 0; i < n; i++) tab[k][i] = -1.0;
    for (int c = n; c < ncols; c++) tab[k][c] = 0.0;

    for (int iter = 0; iter < 400; iter++) {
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
    mt19937 rng(314159);
    for (int n : {10, 12, 14, 16, 18, 20}) {
        double best_val = 1.0;
        int best_k = n;
        uint32_t best_adj[MAXN] = {0};
        uint32_t best_K = 0;

        for (int restart = 0; restart < 50; restart++) {
            uint32_t adj[MAXN] = {0};
            // Seed with a layered tournament (top C_3 -> middle -> bottom) + random flips!
            // That starts with VERY small |K_in| (e.g. 3 or 5)!
            do {
                for (int i = 0; i < n; i++) adj[i] = 0;
                // Put 0->1->2->0 on top, then 0,1,2 -> rest with prob 0.85
                adj[0] |= (1U << 1); adj[1] |= (1U << 2); adj[2] |= (1U << 0);
                double p_fwd = (restart % 2 == 0) ? 0.75 : 0.65;
                for (int i = 0; i < n; i++) {
                    for (int j = i + 1; j < n; j++) {
                        if (i < 3 && j < 3) continue;
                        if ((double)rng() / rng.max() < p_fwd) adj[i] |= (1U << j);
                        else adj[j] |= (1U << i);
                    }
                }
            } while (!is_source_free(n, adj));

            uint32_t K = compute_K_in(n, adj);
            double val = solve_minimax(n, adj, K);
            double lam = (restart % 3 == 0) ? 0.0 : ((restart % 3 == 1) ? 0.005 : 0.015);
            double cur = val + lam * __builtin_popcount(K);
            if (val < best_val) { best_val = val; best_k = __builtin_popcount(K); best_K = K; memcpy(best_adj, adj, sizeof(adj)); }

            int steps = 3000;
            for (int st = 0; st < steps; st++) {
                double temp = 0.03 * pow(0.005, (double)st / steps);
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                adj[u] ^= (1U << v); adj[v] ^= (1U << u);
                if (!is_source_free(n, adj)) {
                    adj[u] ^= (1U << v); adj[v] ^= (1U << u);
                    continue;
                }
                uint32_t nK = compute_K_in(n, adj);
                double nval = solve_minimax(n, adj, nK);
                double nxt = nval + lam * __builtin_popcount(nK);
                if (nval < best_val) { best_val = nval; best_k = __builtin_popcount(nK); best_K = nK; memcpy(best_adj, adj, sizeof(adj)); }
                if (nxt < cur || (double)rng() / rng.max() < exp((cur - nxt) / temp)) {
                    cur = nxt; K = nK; val = nval;
                } else {
                    adj[u] ^= (1U << v); adj[v] ^= (1U << u);
                }
            }
        }
        cout << "n=" << n << " best_val=" << fixed << setprecision(8) << best_val
             << " (1-val=" << (1.0 - best_val) << ") |K_in|=" << best_k << "/" << n << "\n";
        if (best_val < 0.500001) {
            cout << "  !!! COUNTEREXAMPLE <= 0.5 FOUND AT n=" << n << " !!!\n";
            cout << "  K_in=" << best_K << " adj=[";
            for (int i = 0; i < n; i++) cout << best_adj[i] << (i+1<n?",":"");
            cout << "]\n";
        }
    }
    return 0;
}
