#include <bits/stdc++.h>
using namespace std;

// Z_11-equivariant search on R = Paley_11 (0..10) + 11*c vertices in K.
// Each x in K beats <= 5 vertices of R (5/11 < 1/2!).
// If R cap K_in(T) == empty, then A5-pruned(opt-IS) on T^+ with uniform w on R has exact value >= 6/11 > 1/2!

int main() {
    int p11[11] = {0};
    int qr[5] = {1, 3, 4, 5, 9};
    for (int i = 0; i < 11; i++)
        for (int d : qr) p11[i] |= (1 << ((i + d) % 11));

    // All 5-subsets of 0..10 (462 subsets)
    vector<int> all5;
    for (int m = 0; m < (1 << 11); m++)
        if (__builtin_popcount(m) == 5) all5.push_back(m);

    mt19937 rng(20261204);

    for (int c : {2, 3, 4, 5}) {
        int m = 11 * c;
        int n = 11 + m; // up to 66! Use bitset<80> or pair<uint64_t, uint64_t>
        // For c <= 4, n <= 55 < 64! Let's do c = 2, 3, 4 first using uint64_t!
        if (n > 64) continue;

        auto build_adj = [&](const vector<int>& B, const vector<int>& intra,
                             const vector<vector<int>>& inter, uint64_t adj[]) {
            for (int i = 0; i < n; i++) adj[i] = 0;
            for (int i = 0; i < 11; i++) adj[i] = p11[i];
            for (int orb = 0; orb < c; orb++) {
                for (int t = 0; t < 11; t++) {
                    int u = 11 + orb * 11 + t;
                    int s = 0;
                    for (int r = 0; r < 11; r++)
                        if ((B[orb] >> r) & 1) s |= (1 << ((r + t) % 11));
                    adj[u] |= s;
                    for (int r = 0; r < 11; r++)
                        if (!((s >> r) & 1)) adj[r] |= (1ULL << u);
                    // intra-orbit: diffs 1..5
                    for (int d = 1; d <= 5; d++) {
                        int v = 11 + orb * 11 + ((t + d) % 11);
                        if ((intra[orb] >> (d - 1)) & 1) adj[u] |= (1ULL << v);
                        else adj[v] |= (1ULL << u);
                    }
                    // inter-orbit
                    for (int orb2 = orb + 1; orb2 < c; orb2++) {
                        for (int d = 0; d < 11; d++) {
                            int v = 11 + orb2 * 11 + ((t + d) % 11);
                            if ((inter[orb][orb2] >> d) & 1) adj[u] |= (1ULL << v);
                            else adj[v] |= (1ULL << u);
                        }
                    }
                }
            }
        };

        auto eval_equiv = [&](const uint64_t adj[]) -> int {
            int pairs = 0;
            vector<int> reps = {0};
            for (int orb = 0; orb < c; orb++) reps.push_back(11 + orb * 11);
            for (int u : reps) {
                uint64_t in_u = 0;
                for (int v = 0; v < n; v++)
                    if ((adj[v] >> u) & 1ULL) in_u |= (1ULL << v);
                if (!in_u) { pairs += 100; continue; }
                for (int r = 0; r < 11; r++) {
                    if (!((in_u >> r) & 1ULL)) continue;
                    uint64_t out1 = adj[r] & in_u;
                    uint64_t out2 = out1 | (1ULL << r);
                    uint64_t tmp = out1;
                    while (tmp) {
                        int y = __builtin_ctzll(tmp);
                        out2 |= (adj[y] & in_u);
                        tmp &= tmp - 1;
                    }
                    if ((out2 & in_u) == in_u) pairs++;
                }
            }
            return pairs;
        };

        int best_pairs = 1e9;
        vector<int> best_B(c), best_intra(c);
        vector<vector<int>> best_inter(c, vector<int>(c, 0));
        uint64_t adj[64];

        for (int restart = 0; restart < 30; restart++) {
            vector<int> B(c), intra(c);
            vector<vector<int>> inter(c, vector<int>(c, 0));
            for (int i = 0; i < c; i++) {
                B[i] = all5[rng() % all5.size()];
                intra[i] = rng() % 32;
                for (int j = i + 1; j < c; j++) inter[i][j] = rng() % 2048;
            }
            build_adj(B, intra, inter, adj);
            int cur = eval_equiv(adj);
            if (cur < best_pairs) {
                best_pairs = cur; best_B = B; best_intra = intra; best_inter = inter;
            }
            int steps = 8000;
            for (int st = 0; st < steps; st++) {
                double temp = 2.0 * pow(0.005, (double)st / steps);
                int mv = rng() % 10;
                auto oB = B; auto ointra = intra; auto ointer = inter;
                if (mv < 3) {
                    int i = rng() % c;
                    B[i] = all5[rng() % all5.size()];
                } else if (mv < 5) {
                    int i = rng() % c;
                    intra[i] ^= (1 << (rng() % 5));
                } else {
                    int i = rng() % c, j = rng() % (c - 1);
                    if (j >= i) j++;
                    if (i > j) swap(i, j);
                    inter[i][j] ^= (1 << (rng() % 11));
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
        cout << "Paley_11 + 11*" << c << " (n=" << n << "): best rep R-king pairs = " << best_pairs << "\n";
        if (best_pairs == 0) {
            build_adj(best_B, best_intra, best_inter, adj);
            bool sf = true;
            for (int v = 0; v < n; v++) {
                bool hi = false;
                for (int u = 0; u < n; u++) if ((adj[u] >> v) & 1ULL) hi = true;
                if (!hi) sf = false;
            }
            cout << "  *** BOOM!! ZERO R-KINGS FOUND!! n=" << n << " source_free=" << sf << " ***\n";
            cout << "  B = ["; for (int i=0;i<c;i++) cout << best_B[i] << (i+1<c?",":""); cout << "]\n";
            cout << "  intra = ["; for (int i=0;i<c;i++) cout << best_intra[i] << (i+1<c?",":""); cout << "]\n";
            cout << "  inter = [";
            for (int i=0;i<c;i++) for (int j=i+1;j<c;j++) cout << "("<<i<<","<<j<<":"<<best_inter[i][j]<<") ";
            cout << "]\n";
            break;
        }
    }
    return 0;
}
