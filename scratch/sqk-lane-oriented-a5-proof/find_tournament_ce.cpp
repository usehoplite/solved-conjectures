#include <bits/stdc++.h>
using namespace std;

// Search for a source-free tournament T = R U K where R = Paley_7 (0..6),
// every x in K beats <= 3 vertices of R, and R cap K_in(T) == empty!
// If found, uniform weight w(r) = 1/7 on R gives max_{x in K_in(T)} w(N^+[x]) <= 3/7 < 1/2,
// hence A5-pruned(opt-IS) on T^+ has exact weight >= 4/7 > 1/2!!

int main() {
    int p7[7] = {0};
    int qr[3] = {1, 2, 4};
    for (int i = 0; i < 7; i++)
        for (int d : qr) p7[i] |= (1 << ((i + d) % 7));

    vector<int> all3;
    for (int a = 0; a < 7; a++)
        for (int b = a+1; b < 7; b++)
            for (int c = b+1; c < 7; c++)
                all3.push_back((1<<a)|(1<<b)|(1<<c));

    // Also try Z_7-equivariant K with c orbits (so m = 7*c)!
    // In a Z_7-equivariant tournament, we only need to check u=0 (in R) and u=(orbit, 0) (in K)!
    // Let's test BOTH free SA (m=10, 14, 21) AND Z_7-equivariant SA (c=1, 2, 3, 4, 5)!
    mt19937 rng(98765);

    cout << "=== Z_7-equivariant search on Paley_7 + 7*c vertices ===\n";
    // Each orbit i in 0..c-1 has a base 3-subset B[i] of Z_7 (shifted by +t mod 7 for vertex (i, t)).
    // Intra-orbit i: circulant tournament on Z_7 (3 diffs out of {1,2,3}, or {1,2,4} vs {1,3,5}, etc., 8 choices).
    // Inter-orbit (i, j) with i < j: 7-bit mask M[i][j] where bit d means (i, 0) -> (j, d).
    for (int c : {2, 3, 4, 5}) {
        int m = 7 * c;
        int n = 7 + m;
        int best_pairs = 1e9;
        vector<int> best_B(c);
        vector<int> best_intra(c);
        vector<vector<int>> best_inter(c, vector<int>(c, 0));

        auto build_adj = [&](const vector<int>& B, const vector<int>& intra,
                             const vector<vector<int>>& inter, uint64_t adj[]) {
            for (int i = 0; i < n; i++) adj[i] = 0;
            for (int i = 0; i < 7; i++) adj[i] = p7[i];
            for (int orb = 0; orb < c; orb++) {
                for (int t = 0; t < 7; t++) {
                    int u = 7 + orb * 7 + t;
                    // shifted B[orb]
                    int s = 0;
                    for (int r = 0; r < 7; r++)
                        if ((B[orb] >> r) & 1) s |= (1 << ((r + t) % 7));
                    adj[u] |= s;
                    for (int r = 0; r < 7; r++)
                        if (!((s >> r) & 1)) adj[r] |= (1ULL << u);
                    // intra-orbit
                    for (int d = 1; d <= 3; d++) {
                        int v = 7 + orb * 7 + ((t + d) % 7);
                        if ((intra[orb] >> (d - 1)) & 1) adj[u] |= (1ULL << v);
                        else adj[v] |= (1ULL << u);
                    }
                    // inter-orbit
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

        auto eval_equiv = [&](const uint64_t adj[]) -> int {
            // Check u = 0 (in R) and u = 7 + orb*7 (in K) for orb=0..c-1
            int pairs = 0;
            vector<int> reps = {0};
            for (int orb = 0; orb < c; orb++) reps.push_back(7 + orb * 7);
            for (int u : reps) {
                uint64_t in_u = 0;
                for (int v = 0; v < n; v++)
                    if ((adj[v] >> u) & 1ULL) in_u |= (1ULL << v);
                if (!in_u) { pairs += 100; continue; }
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
                    if ((out2 & in_u) == in_u) pairs++;
                }
            }
            return pairs;
        };

        // Distinct Z_7-orbit representatives of 3-subsets of Z_7: there are 35/7 = 5 orbits!
        vector<int> orb3 = {
            (1<<0)|(1<<1)|(1<<2), // {0,1,2}
            (1<<0)|(1<<1)|(1<<3), // {0,1,3}
            (1<<0)|(1<<1)|(1<<4), // {0,1,4}
            (1<<0)|(1<<1)|(1<<5), // {0,1,5}
            (1<<0)|(1<<2)|(1<<4), // {0,2,4} (cyclic)
        };

        uint64_t adj[64];
        for (int restart = 0; restart < 40; restart++) {
            vector<int> B(c), intra(c);
            vector<vector<int>> inter(c, vector<int>(c, 0));
            for (int i = 0; i < c; i++) {
                B[i] = orb3[rng() % orb3.size()];
                intra[i] = rng() % 8;
                for (int j = i + 1; j < c; j++) inter[i][j] = rng() % 128;
            }
            build_adj(B, intra, inter, adj);
            int cur = eval_equiv(adj);
            if (cur < best_pairs) {
                best_pairs = cur; best_B = B; best_intra = intra; best_inter = inter;
            }
            int steps = 6000;
            for (int st = 0; st < steps; st++) {
                double temp = 1.5 * pow(0.01, (double)st / steps);
                int mv = rng() % 10;
                auto oB = B; auto ointra = intra; auto ointer = inter;
                if (mv < 2) {
                    int i = rng() % c;
                    B[i] = all3[rng() % all3.size()];
                } else if (mv < 4) {
                    int i = rng() % c;
                    intra[i] ^= (1 << (rng() % 3));
                } else {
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
        cout << "c=" << c << " (n=" << n << "): best rep R-king pairs = " << best_pairs << "\n";
        if (best_pairs == 0) {
            build_adj(best_B, best_intra, best_inter, adj);
            // Full check on ALL n vertices!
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
