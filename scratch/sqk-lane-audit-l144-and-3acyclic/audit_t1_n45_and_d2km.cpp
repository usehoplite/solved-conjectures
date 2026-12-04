#include <bits/stdc++.h>
using namespace std;

// Exhaustively enumerate all strictly oriented source-free digraphs of order n=4 and n=5
// and check if ANY has a vertex c such that EVERY small QK (size <= n/2) puts c at distance 2.
int check_exhaustive(int n) {
    int num_pairs = n * (n - 1) / 2;
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    long long total_states = 1;
    for (int i = 0; i < num_pairs; i++) total_states *= 3;

    int sf_count = 0;
    int all_dist2_count = 0;
    int all_dist0_count = 0;
    int max_sz = n / 2;
    int all_mask = (1 << n) - 1;

    for (long long s = 0; s < total_states; s++) {
        int adj[8] = {0};
        int indeg[8] = {0};
        long long x = s;
        for (int e = 0; e < num_pairs; e++) {
            int t = x % 3;
            x /= 3;
            int u = pairs[e].first, v = pairs[e].second;
            if (t == 1) { adj[u] |= (1 << v); indeg[v]++; }
            else if (t == 2) { adj[v] |= (1 << u); indeg[u]++; }
        }
        bool sf = true;
        for (int i = 0; i < n; i++) if (indeg[i] == 0) { sf = false; break; }
        if (!sf) continue;
        sf_count++;

        int undir[8] = {0}, reach2[8] = {0};
        for (int u = 0; u < n; u++) {
            int r = (1 << u) | adj[u];
            for (int v = 0; v < n; v++) {
                if ((adj[u] >> v) & 1) {
                    r |= adj[v];
                    undir[u] |= (1 << v);
                    undir[v] |= (1 << u);
                }
            }
            reach2[u] = r;
        }

        // Find all small QKs (size <= max_sz)
        vector<int> qks;
        for (int mask = 1; mask < (1 << n); mask++) {
            int sz = __builtin_popcount(mask);
            if (sz > max_sz) continue;
            // check independence
            bool indep = true;
            int cov = 0;
            for (int u = 0; u < n; u++) {
                if ((mask >> u) & 1) {
                    if (undir[u] & mask) { indep = false; break; }
                    cov |= reach2[u];
                }
            }
            if (indep && cov == all_mask) qks.push_back(mask);
        }
        if (qks.empty()) {
            cerr << "COUNTEREXAMPLE TO SQK AT n=" << n << "!\n";
            return -1;
        }
        for (int c = 0; c < n; c++) {
            bool all2 = true, all0 = true;
            for (int q : qks) {
                if ((q >> c) & 1) { all2 = false; }
                else {
                    all0 = false;
                    // check if dist 1
                    bool d1 = false;
                    for (int u = 0; u < n; u++) {
                        if (((q >> u) & 1) && ((adj[u] >> c) & 1)) { d1 = true; break; }
                    }
                    if (d1) all2 = false;
                }
            }
            if (all2) all_dist2_count++;
            if (all0) all_dist0_count++;
        }
    }
    cout << "n=" << n << ": strictly_oriented_sf=" << sf_count
         << ", (D,c)_all_dist2=" << all_dist2_count
         << ", (D,c)_all_dist0=" << all_dist0_count << "\n";
    return all_dist2_count;
}

int main() {
    check_exhaustive(3);
    check_exhaustive(4);
    check_exhaustive(5);
    return 0;
}
