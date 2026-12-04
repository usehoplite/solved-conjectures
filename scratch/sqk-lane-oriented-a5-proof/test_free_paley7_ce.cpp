#include <bits/stdc++.h>
using namespace std;

// Free (non-equivariant) SA on T = Paley_7 (0..6) U K (7..7+m-1),
// where every x in K beats <= 3 vertices of R = Paley_7.
// Goal: drive total (u, r) pairs (where r in R is a 2-king of N^-(u)) to 0!

int main() {
    int p7[7] = {0};
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) p7[i] |= (1 << ((i + d) % 7));

    vector<int> all_le3;
    for (int m = 0; m < (1 << 7); m++)
        if (__builtin_popcount(m) <= 3) all_le3.push_back(m);

    mt19937 rng(2026);

    for (int m : {14, 21, 28, 35}) {
        int n = 7 + m;
        uint64_t adj[64] = {0};
        uint64_t best_adj[64] = {0};

        auto eval = [&](const uint64_t a[]) -> pair<int, int> {
            int pairs = 0;
            int r_mask = 0;
            for (int u = 0; u < n; u++) {
                uint64_t in_u = 0;
                for (int v = 0; v < n; v++)
                    if ((a[v] >> u) & 1ULL) in_u |= (1ULL << v);
                if (!in_u) { pairs += 100; continue; }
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
                        r_mask |= (1 << r);
                    }
                }
            }
            return {pairs, __builtin_popcount(r_mask)};
        };

        int best_p = 1e9, best_rk = 7;
        for (int restart = 0; restart < 15; restart++) {
            for (int i = 0; i < n; i++) adj[i] = 0;
            for (int i = 0; i < 7; i++) adj[i] = p7[i];
            for (int i = 0; i < m; i++) {
                int s = all_le3[rng() % all_le3.size()];
                adj[7+i] = s;
                for (int r = 0; r < 7; r++)
                    if (!((s >> r) & 1)) adj[r] |= (1ULL << (7+i));
            }
            for (int i = 0; i < m; i++)
                for (int j = i+1; j < m; j++)
                    if (rng() & 1) adj[7+i] |= (1ULL << (7+j));
                    else adj[7+j] |= (1ULL << (7+i));

            auto [cur_p, cur_rk] = eval(adj);
            if (cur_p < best_p) { best_p = cur_p; best_rk = cur_rk; memcpy(best_adj, adj, sizeof(adj)); }

            int steps = 12000;
            for (int st = 0; st < steps; st++) {
                double temp = 1.5 * pow(0.005, (double)st / steps);
                int mv = rng() % 5;
                if (mv == 0) {
                    // change S_x for some x in K
                    int x = 7 + (rng() % m);
                    int old_s = (int)(adj[x] & 127ULL);
                    int new_s = all_le3[rng() % all_le3.size()];
                    if (new_s == old_s) continue;
                    adj[x] = (adj[x] & ~127ULL) | new_s;
                    for (int r = 0; r < 7; r++) {
                        if ((new_s >> r) & 1) adj[r] &= ~(1ULL << x);
                        else adj[r] |= (1ULL << x);
                    }
                    auto [np, nrk] = eval(adj);
                    if (np <= cur_p || (double)rng() / rng.max() < exp((cur_p - np) / temp)) {
                        cur_p = np; cur_rk = nrk;
                        if (cur_p < best_p) { best_p = cur_p; best_rk = cur_rk; memcpy(best_adj, adj, sizeof(adj)); if (best_p == 0) break; }
                    } else {
                        adj[x] = (adj[x] & ~127ULL) | old_s;
                        for (int r = 0; r < 7; r++) {
                            if ((old_s >> r) & 1) adj[r] &= ~(1ULL << x);
                            else adj[r] |= (1ULL << x);
                        }
                    }
                } else {
                    int i = rng() % m, j = rng() % (m - 1);
                    if (j >= i) j++;
                    adj[7+i] ^= (1ULL << (7+j));
                    adj[7+j] ^= (1ULL << (7+i));
                    auto [np, nrk] = eval(adj);
                    if (np <= cur_p || (double)rng() / rng.max() < exp((cur_p - np) / temp)) {
                        cur_p = np; cur_rk = nrk;
                        if (cur_p < best_p) { best_p = cur_p; best_rk = cur_rk; memcpy(best_adj, adj, sizeof(adj)); if (best_p == 0) break; }
                    } else {
                        adj[7+i] ^= (1ULL << (7+j));
                        adj[7+j] ^= (1ULL << (7+i));
                    }
                }
            }
            if (best_p == 0) break;
        }
        cout << "Free SA m=" << m << " (n=" << n << "): best pairs=" << best_p << ", |R cap K_in|=" << best_rk << "\n";
        if (best_p == 0) {
            cout << "  *** BOOM!! COUNTEREXAMPLE FOUND AT n=" << n << "!! ***\n";
            cout << "  adj = [";
            for (int i = 0; i < n; i++) cout << best_adj[i] << (i+1<n?",":"");
            cout << "]\n";
            break;
        }
    }
    return 0;
}
