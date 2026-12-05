#include <bits/stdc++.h>
using namespace std;

bool is_sc(int n, const vector<int>& adj) {
    int full = (1 << n) - 1;
    for (int s = 0; s < n; ++s) {
        int vis = 1 << s, q[32], qh = 0, qt = 0;
        q[qt++] = s;
        while (qh < qt) {
            int u = q[qh++];
            int nxt = adj[u] & ~vis;
            while (nxt) { int v = __builtin_ctz(nxt); vis |= (1 << v); q[qt++] = v; nxt &= nxt - 1; }
        }
        if (vis != full) return false;
    }
    return true;
}

// Check semi-kings, and check if for random weights w there is ALWAYS a semi-king with Psi(u) >= W/2
int main() {
    mt19937 rng(20261205);
    int total = 0, no_semiking = 0;
    int semiking_psi_fail = 0, any_qu_psi_fail = 0;
    int semiking_cov_fail = 0;

    for (int trial = 0; trial < 30000; ++trial) {
        int n = 5 + (rng() % 8); // 5..12
        vector<int> non(n, 0);
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u) for (int v = u+1; v < n; ++v) pairs.push_back({u,v});
        shuffle(pairs.begin(), pairs.end(), rng);
        double p = 0.25 + 0.7 * (rng() % 100) / 100.0;
        for (auto [u,v] : pairs) {
            if ((rng() % 1000) / 1000.0 < p && (non[u] & non[v]) == 0) {
                non[u] |= (1 << v); non[v] |= (1 << u);
            }
        }
        vector<int> adj(n, 0);
        for (int u = 0; u < n; ++u) {
            for (int v = u+1; v < n; ++v) {
                if ((non[u] >> v) & 1) continue;
                if (rng() & 1) adj[u] |= (1 << v);
                else adj[v] |= (1 << u);
            }
        }
        if (!is_sc(n, adj)) continue;
        total++;
        int full = (1 << n) - 1;
        vector<int> out1(n), out2(n);
        for (int u = 0; u < n; ++u) {
            out1[u] = adj[u] | (1 << u);
            int m = out1[u], x = adj[u];
            while (x) { int v = __builtin_ctz(x); m |= adj[v]; x &= x - 1; }
            out2[u] = m;
        }
        vector<int> semikings;
        for (int u = 0; u < n; ++u) {
            if ((out2[u] | non[u]) == full) semikings.push_back(u);
        }
        if (semikings.empty()) {
            no_semiking++;
            if (no_semiking <= 2) {
                cout << "NO SEMI-KING! n=" << n << " adj: ";
                for (int x : adj) cout << x << " ";
                cout << "\n";
            }
        }

        // Test 3 random weights (including sparse!)
        for (int wt = 0; wt < 3; ++wt) {
            vector<int> w(n, 0);
            int W = 0;
            if (wt == 0) {
                for (int i = 0; i < n; ++i) { w[i] = 1; W++; }
            } else if (wt == 1) {
                for (int i = 0; i < n; ++i) { w[i] = rng() % 10; W += w[i]; }
            } else {
                // sparse: put weight on non-semikings if any!
                for (int i = 0; i < n; ++i) {
                    if ((out2[i] | non[i]) != full) { w[i] = 1 + (rng() % 5); W += w[i]; }
                }
            }
            if (W == 0) continue;

            // Check semi-king with Psi(u) >= W/2
            bool sk_psi = false, sk_cov = false;
            for (int u : semikings) {
                int psi2 = 0;
                for (int i = 0; i < n; ++i) {
                    if ((out1[u] >> i) & 1) psi2 += 2 * w[i];
                    else if ((non[u] >> i) & 1) psi2 += w[i];
                }
                if (psi2 >= W) sk_psi = true;
                // best king of non[u]
                int ng = non[u];
                int best_cov = 0;
                if (ng == 0) {
                    for (int i = 0; i < n; ++i) if ((out1[u] >> i) & 1) best_cov += w[i];
                } else {
                    int x = ng;
                    while (x) {
                        int k = __builtin_ctz(x);
                        // check if k is king of D[ng]
                        int r2 = (out1[k] & ng);
                        int y = adj[k] & ng;
                        while (y) { int v = __builtin_ctz(y); r2 |= (adj[v] & ng); y &= y - 1; }
                        if (r2 == ng) {
                            int c = out1[u] | out1[k];
                            int cw = 0;
                            for (int i = 0; i < n; ++i) if ((c >> i) & 1) cw += w[i];
                            best_cov = max(best_cov, cw);
                        }
                        x &= x - 1;
                    }
                }
                if (2 * best_cov >= W) sk_cov = true;
            }
            if (!sk_psi) semiking_psi_fail++;
            if (!sk_cov) semiking_cov_fail++;

            // Check ANY u with Psi(u) >= W/2 and some king k of non[u] making {u,k} QK
            bool qu_psi = false;
            for (int u = 0; u < n; ++u) {
                int psi2 = 0;
                for (int i = 0; i < n; ++i) {
                    if ((out1[u] >> i) & 1) psi2 += 2 * w[i];
                    else if ((non[u] >> i) & 1) psi2 += w[i];
                }
                if (psi2 < W) continue;
                int ng = non[u];
                if (ng == 0) {
                    if (out2[u] == full) { qu_psi = true; break; }
                } else {
                    // best king k of non[u]
                    int best_k = -1, best_kw = -1, best_kc = -1;
                    int x = ng;
                    while (x) {
                        int k = __builtin_ctz(x);
                        int cov = out1[k] & ng;
                        int kw = 0, kc = __builtin_popcount(cov);
                        for (int i = 0; i < n; ++i) if ((cov >> i) & 1) kw += w[i];
                        if (kw > best_kw || (kw == best_kw && kc > best_kc)) {
                            best_kw = kw; best_kc = kc; best_k = k;
                        }
                        x &= x - 1;
                    }
                    if ((out2[u] | out2[best_k]) == full) { qu_psi = true; break; }
                }
            }
            if (!qu_psi) any_qu_psi_fail++;
        }
    }
    cout << "Total SC alpha<=2: " << total << "\n";
    cout << "no_semiking: " << no_semiking << "\n";
    cout << "semiking_psi_fail: " << semiking_psi_fail << "\n";
    cout << "semiking_cov_fail: " << semiking_cov_fail << "\n";
    cout << "any_qu_psi_fail: " << any_qu_psi_fail << "\n";
    return 0;
}
