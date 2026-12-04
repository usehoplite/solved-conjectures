#include <bits/stdc++.h>
using namespace std;

// Print the exact best Z_7-equivariant Paley_7 + 7*c configuration and see WHICH reps have R-kings!
// Also allow B[i] to have ANY size <= 3 (0, 1, 2, or 3)!
int main() {
    int p7[7] = {0};
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) p7[i] |= (1 << ((i + d) % 7));

    vector<int> all_le3;
    for (int m = 0; m < (1 << 7); m++)
        if (__builtin_popcount(m) <= 3) all_le3.push_back(m);

    mt19937 rng(424242);
    int c = 3;
    int n = 7 + 7 * c;

    auto build_adj = [&](const vector<int>& B, const vector<int>& intra,
                         const vector<vector<int>>& inter, uint64_t adj[]) {
        for (int i = 0; i < n; i++) adj[i] = 0;
        for (int i = 0; i < 7; i++) adj[i] = p7[i];
        for (int orb = 0; orb < c; orb++) {
            for (int t = 0; t < 7; t++) {
                int u = 7 + orb * 7 + t;
                int s = 0;
                for (int r = 0; r < 7; r++)
                    if ((B[orb] >> r) & 1) s |= (1 << ((r + t) % 7));
                adj[u] |= s;
                for (int r = 0; r < 7; r++)
                    if (!((s >> r) & 1)) adj[r] |= (1ULL << u);
                for (int d = 1; d <= 3; d++) {
                    int v = 7 + orb * 7 + ((t + d) % 7);
                    if ((intra[orb] >> (d - 1)) & 1) adj[u] |= (1ULL << v);
                    else adj[v] |= (1ULL << u);
                }
                for (int orb2 = orb + 1; orb2 < c; orb2++) {
                    for (int d = 0; d < 7; d++) {
                        int v = 7 + orb2 * 7 + ((t + d) % 7);
                        if ((inter[orb][orb2] >> d) & 1) adj[u] |= (1ULL << v);
                        else adj[v] |= (1ULL << u);
                    }
                }
            }
        }
    };

    auto eval_equiv = [&](const uint64_t adj[], bool verbose=false) -> int {
        int pairs = 0;
        vector<int> reps = {0};
        for (int orb = 0; orb < c; orb++) reps.push_back(7 + orb * 7);
        for (int u : reps) {
            uint64_t in_u = 0;
            for (int v = 0; v < n; v++)
                if ((adj[v] >> u) & 1ULL) in_u |= (1ULL << v);
            if (!in_u) { pairs += 100; continue; }
            vector<int> rks;
            for (int r = 0; r < 7; r++) {
                if (!((in_u >> r) & 1ULL)) continue;
                uint64_t out1 = adj[r] & in_u;
                uint64_t out2 = out1 | (1ULL << r);
                uint64_t tmp = out1;
                while (tmp) {
                    int y = __builtin_ctzll(tmp);
                    out2 |= (adj[y] & in_u);
                    tmp &= tmp - 1;
                }
                if ((out2 & in_u) == in_u) { pairs++; rks.push_back(r); }
            }
            if (verbose) {
                cout << "  rep u=" << u << " (|in_u|=" << __builtin_popcountll(in_u) << ") R-kings=[";
                for (int r : rks) cout << r << " ";
                cout << "]\n";
            }
        }
        return pairs;
    };

    int best_pairs = 1e9;
    vector<int> best_B(c), best_intra(c);
    vector<vector<int>> best_inter(c, vector<int>(c, 0));
    uint64_t adj[64];

    for (int restart = 0; restart < 100; restart++) {
        vector<int> B(c), intra(c);
        vector<vector<int>> inter(c, vector<int>(c, 0));
        for (int i = 0; i < c; i++) {
            B[i] = all_le3[rng() % all_le3.size()];
            intra[i] = rng() % 8;
            for (int j = i + 1; j < c; j++) inter[i][j] = rng() % 128;
        }
        build_adj(B, intra, inter, adj);
        int cur = eval_equiv(adj);
        if (cur < best_pairs) { best_pairs = cur; best_B = B; best_intra = intra; best_inter = inter; }
        int steps = 10000;
        for (int st = 0; st < steps; st++) {
            double temp = 1.5 * pow(0.005, (double)st / steps);
            int mv = rng() % 10;
            auto oB = B; auto ointra = intra; auto ointer = inter;
            if (mv < 2) B[rng() % c] = all_le3[rng() % all_le3.size()];
            else if (mv < 4) intra[rng() % c] ^= (1 << (rng() % 3));
            else {
                int i = rng() % c, j = rng() % (c - 1);
                if (j >= i) j++;
                if (i > j) swap(i, j);
                inter[i][j] ^= (1 << (rng() % 7));
            }
            build_adj(B, intra, inter, adj);
            int nxt = eval_equiv(adj);
            if (nxt <= cur || (double)rng() / rng.max() < exp((cur - nxt) / temp)) {
                cur = nxt;
                if (cur < best_pairs) {
                    best_pairs = cur; best_B = B; best_intra = intra; best_inter = inter;
                    if (best_pairs == 0) break;
                }
            } else {
                B = oB; intra = ointra; inter = ointer;
            }
        }
        if (best_pairs == 0) break;
    }
    cout << "Best pairs = " << best_pairs << "\n";
    build_adj(best_B, best_intra, best_inter, adj);
    eval_equiv(adj, true);
    for (int i = 0; i < c; i++) {
        cout << "  orb " << i << ": B=[";
        for (int r = 0; r < 7; r++) if ((best_B[i]>>r)&1) cout << r << " ";
        cout << "] intra=" << best_intra[i] << "\n";
    }
    return 0;
}
