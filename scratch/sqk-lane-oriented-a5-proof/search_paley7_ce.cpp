#include <bits/stdc++.h>
using namespace std;

// R = Paley_7 (0..6), K = m vertices, each x in K beats a 3-subset S_x of R.
// Goal: orient K (keeping R = Paley_7 and K <-> R fixed) to MINIMIZE |R cap K_in(T)|!
// Even better: allow S_x to be ANY 3-subset of R, or fix S_x to the 21 triples (or 21 triples + extra).

int main() {
    int p7[7] = {0};
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) p7[i] |= (1 << ((i + d) % 7));

    // Collect the 21 required triples for arcs of Paley_7
    vector<int> triples;
    vector<tuple<int,int,int>> arcs;
    for (int r = 0; r < 7; r++) {
        for (int u = 0; u < 7; u++) {
            if ((p7[r] >> u) & 1) {
                int w = -1;
                for (int t = 0; t < 7; t++)
                    if (((p7[r] >> t) & 1) && ((p7[t] >> u) & 1)) w = t;
                arcs.push_back({r, u, w});
                triples.push_back((1 << r) | (1 << u) | (1 << w));
            }
        }
    }
    // Also collect the remaining 14 3-subsets (7 cyclic triples + 7 other)
    vector<int> all3;
    for (int a = 0; a < 7; a++)
        for (int b = a+1; b < 7; b++)
            for (int c = b+1; c < 7; c++)
                all3.push_back((1<<a)|(1<<b)|(1<<c));

    // Try with m = 21 (the 21 triples) and m = 35 (all 35 triples)
    for (int mode = 0; mode < 2; mode++) {
        vector<int> S = (mode == 0) ? triples : all3;
        int m = (int)S.size();
        int n = 7 + m;
        // Forced arcs between i, j in 0..m-1? Only if mode==0; in general let SA optimize!
        // Represent adj as uint64_t[64]
        uint64_t adj[64] = {0};
        for (int i = 0; i < 7; i++) adj[i] = p7[i];
        for (int i = 0; i < m; i++) {
            adj[7 + i] = S[i];
            for (int r = 0; r < 7; r++)
                if (!((S[i] >> r) & 1)) adj[r] |= (1ULL << (7 + i));
        }

        // Precompute forced arcs for the 21 triples if mode == 0
        bool is_forced[64][64] = {false};
        if (mode == 0) {
            for (int i = 0; i < m; i++) {
                auto [r1, u1, w1] = arcs[i];
                for (int j = 0; j < m; j++) {
                    if (i == j) continue;
                    if (((S[j] >> u1) & 1) && !((S[j] >> r1) & 1)) {
                        is_forced[i][j] = true;
                    }
                }
            }
        }

        auto eval_score = [&](const uint64_t a[]) -> pair<int, int> {
            // Return (total number of pairs (u, r) where r in R is a 2-king of N^-(u), |R cap K_in|)
            int pairs = 0;
            uint64_t r_kin = 0;
            for (int u = 0; u < n; u++) {
                uint64_t in_u = 0;
                for (int v = 0; v < n; v++)
                    if ((a[v] >> u) & 1ULL) in_u |= (1ULL << v);
                if (!in_u) continue;
                for (int r = 0; r < 7; r++) {
                    if (!((in_u >> r) & 1ULL)) continue;
                    uint64_t out1 = a[r] & in_u;
                    uint64_t out2 = out1 | (1ULL << r);
                    uint64_t tmp = out1;
                    while (tmp) {
                        int y = __builtin_ctzll(tmp);
                        out2 |= (a[y] & in_u);
                        tmp &= tmp - 1;
                    }
                    if ((out2 & in_u) == in_u) {
                        pairs++;
                        r_kin |= (1ULL << r);
                    }
                }
            }
            return {pairs, __builtin_popcountll(r_kin)};
        };

        mt19937 rng(12345 + mode);
        int best_pairs = 1e9, best_rk = 7;
        uint64_t best_adj[64];

        for (int restart = 0; restart < 20; restart++) {
            // Initialize K orientation
            for (int i = 0; i < m; i++) adj[7 + i] = S[i];
            for (int i = 0; i < m; i++) {
                for (int j = i + 1; j < m; j++) {
                    if (is_forced[i][j]) adj[7+i] |= (1ULL << (7+j));
                    else if (is_forced[j][i]) adj[7+j] |= (1ULL << (7+i));
                    else if (rng() & 1) adj[7+i] |= (1ULL << (7+j));
                    else adj[7+j] |= (1ULL << (7+i));
                }
            }
            auto [cur_p, cur_rk] = eval_score(adj);
            if (cur_p < best_pairs) { best_pairs = cur_p; best_rk = cur_rk; memcpy(best_adj, adj, sizeof(adj)); }
            int steps = 4000;
            for (int st = 0; st < steps; st++) {
                double temp = 1.5 * pow(0.01, (double)st / steps);
                int i = rng() % m, j = rng() % (m - 1);
                if (j >= i) j++;
                if (is_forced[i][j] || is_forced[j][i]) continue;
                adj[7+i] ^= (1ULL << (7+j));
                adj[7+j] ^= (1ULL << (7+i));
                auto [np, nrk] = eval_score(adj);
                if (np <= cur_p || (double)rng() / rng.max() < exp((cur_p - np) / temp)) {
                    cur_p = np; cur_rk = nrk;
                    if (cur_p < best_pairs) {
                        best_pairs = cur_p; best_rk = cur_rk;
                        memcpy(best_adj, adj, sizeof(adj));
                        if (best_pairs == 0) break;
                    }
                } else {
                    adj[7+i] ^= (1ULL << (7+j));
                    adj[7+j] ^= (1ULL << (7+i));
                }
            }
            if (best_pairs == 0) break;
        }
        cout << "mode=" << mode << " (m=" << m << ", n=" << n << "): best (u,r) king pairs = "
             << best_pairs << ", |R cap K_in| = " << best_rk << "\n";
        if (best_pairs == 0) {
            // Check source-free!
            bool sf = true;
            for (int v = 0; v < n; v++) {
                bool has_in = false;
                for (int u = 0; u < n; u++) if ((best_adj[u] >> v) & 1ULL) has_in = true;
                if (!has_in) sf = false;
            }
            cout << "  FOUND ZERO R-KINGS!! source_free=" << sf << "\n";
            cout << "  adj = [";
            for (int i = 0; i < n; i++) cout << best_adj[i] << (i+1<n ? "," : "");
            cout << "]\n";
        }
    }
    return 0;
}
