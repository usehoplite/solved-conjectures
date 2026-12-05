#include <bits/stdc++.h>
using namespace std;

inline int N1_closed(const int* adj, int mask) {
    int res = mask, m = mask;
    while (m) {
        int lsb = m & -m;
        res |= adj[__builtin_ctz(lsb)];
        m ^= lsb;
    }
    return res;
}

inline bool is_indep(const int* adj, int mask) {
    int m = mask;
    while (m) {
        int lsb = m & -m;
        if (adj[__builtin_ctz(lsb)] & mask) return false;
        m ^= lsb;
    }
    return true;
}

bool has_qk_covering_T(const int* adj, int n, int T) {
    int full = (1 << n) - 1;
    for (int m = 1; m <= full; ++m) {
        if (!is_indep(adj, m)) continue;
        int n1 = N1_closed(adj, m);
        if ((n1 & T) != T) continue;
        if (N1_closed(adj, n1) == full) return true;
    }
    return false;
}

int main() {
    cout << "=== Hard-Regime OKP-Support 100%-Coverage Search ===" << endl;
    cout << "Enforcing: every r in V\\T has at least one arc into T, and NO r beats all of T!" << endl;
    mt19937_64 rng(273009);

    // Test T = C2 (0<->1) for n = 6, 7, 8, 9, 10
    // Every r in {2..n-1} beats EXACTLY one of {0, 1}!
    for (int n = 6; n <= 10; ++n) {
        int trials = (n <= 8) ? 100000 : 20000;
        int fails = 0;
        for (int t = 0; t < trials; ++t) {
            int adj[12] = {0};
            adj[0] = 2; adj[1] = 1;
            // Assign each r in 2..n-1 to beat either 0 or 1 (not both)
            for (int r = 2; r < n; ++r) {
                int target = (r % 2 == 0) ? 0 : 1;
                if (t % 3 == 0) target = rng() % 2;
                adj[r] |= (1 << target);
                // Optional arcs from 0, 1 to r
                if (rng() % 3 == 0) adj[0] |= (1 << r);
                if (rng() % 3 == 0) adj[1] |= (1 << r);
            }
            // Random arcs inside R = {2..n-1} (including oriented, dense, sparse, digons)
            int mode = t % 4;
            for (int u = 2; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (mode == 0) { // tournament on R
                        if (rng() & 1) adj[u] |= (1 << v);
                        else adj[v] |= (1 << u);
                    } else if (mode == 1) { // oriented p=0.4
                        int r = rng() % 10;
                        if (r < 4) adj[u] |= (1 << v);
                        else if (r < 8) adj[v] |= (1 << u);
                    } else if (mode == 2) { // digons allowed p=0.5
                        if (rng() & 1) adj[u] |= (1 << v);
                        if (rng() & 1) adj[v] |= (1 << u);
                    } else { // dense digons p=0.7
                        if (rng() % 10 < 7) adj[u] |= (1 << v);
                        if (rng() % 10 < 7) adj[v] |= (1 << u);
                    }
                }
            }
            if (!has_qk_covering_T(adj, n, 3)) {
                fails++;
                if (fails <= 3) {
                    cout << "COUNTEREXAMPLE T=C2 n=" << n << ": adj=[";
                    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
                    cout << "]" << endl;
                }
            }
        }
        cout << "T=C2 hard-regime n=" << n << ": fails=" << fails << "/" << trials << endl;
    }

    // Test T = C4 (0->1->2->3->0) for n = 7, 8, 9, 10
    // Every r in {4..n-1} beats 1 or 2 vertices of T
    for (int n = 7; n <= 10; ++n) {
        int trials = (n <= 8) ? 80000 : 20000;
        int fails = 0;
        for (int t = 0; t < trials; ++t) {
            int adj[12] = {0};
            adj[0] = 2; adj[1] = 4; adj[2] = 8; adj[3] = 1;
            for (int r = 4; r < n; ++r) {
                adj[r] |= (1 << (rng() % 4));
                if (rng() % 2) adj[r] |= (1 << (rng() % 4));
                for (int u = 0; u < 4; ++u) {
                    if (rng() % 4 == 0) adj[u] |= (1 << r);
                }
            }
            int mode = t % 3;
            for (int u = 4; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (mode == 0) {
                        if (rng() & 1) adj[u] |= (1 << v);
                        else adj[v] |= (1 << u);
                    } else if (mode == 1) {
                        int r = rng() % 10;
                        if (r < 4) adj[u] |= (1 << v);
                        else if (r < 8) adj[v] |= (1 << u);
                    } else {
                        if (rng() & 1) adj[u] |= (1 << v);
                        if (rng() & 1) adj[v] |= (1 << u);
                    }
                }
            }
            if (!has_qk_covering_T(adj, n, 15)) {
                fails++;
                if (fails <= 3) {
                    cout << "COUNTEREXAMPLE T=C4 n=" << n << ": adj=[";
                    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 < n ? "," : "");
                    cout << "]" << endl;
                }
            }
        }
        cout << "T=C4 hard-regime n=" << n << ": fails=" << fails << "/" << trials << endl;
    }
    return 0;
}
