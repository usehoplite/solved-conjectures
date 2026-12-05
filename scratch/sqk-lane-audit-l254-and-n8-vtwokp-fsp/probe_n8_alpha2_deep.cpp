#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>

using namespace std;

struct QK { int mask, cov, sz; };

vector<QK> get_qks(const vector<int>& adj) {
    int n = (int)adj.size(), full = (1 << n) - 1;
    vector<QK> res;
    for (int m = 1; m <= full; ++m) {
        bool indep = true;
        int n1 = m;
        for (int t = m; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            if (adj[u] & m) { indep = false; break; }
            n1 |= adj[u];
        }
        if (!indep) continue;
        int n2 = n1;
        for (int t = n1; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            n2 |= adj[u];
        }
        if (n2 == full) res.push_back({m, n1, __builtin_popcount(m)});
    }
    return res;
}

bool has_strong_p(const vector<int>& adj, const vector<QK>& qks) {
    int n = (int)adj.size(), full = (1 << n) - 1, k = (int)qks.size();
    for (int i = 0; i < k; ++i)
        for (int j = i; j < k; ++j)
            if (qks[i].sz + qks[j].sz <= n && (qks[i].cov | qks[j].cov) == full)
                return true;
    return false;
}

bool has_out_kernel(const vector<int>& adj, int mask) {
    for (int sub = mask; sub > 0; sub = (sub - 1) & mask) {
        bool indep = true;
        int cov = sub;
        for (int m = sub; m; m &= m - 1) {
            int u = __builtin_ctz(m);
            if (adj[u] & sub) { indep = false; break; }
            cov |= (adj[u] & mask);
        }
        if (indep && cov == mask) return true;
    }
    return mask == 0;
}

bool is_two_okp(const vector<int>& adj) {
    int n = (int)adj.size(), full = (1 << n) - 1;
    vector<uint8_t> ok(1 << n, 0);
    ok[0] = 1;
    for (int m = 1; m <= full; ++m) {
        bool all_sub = true;
        for (int t = m; t; t &= t - 1) {
            int u = __builtin_ctz(t);
            if (!ok[m ^ (1 << u)]) { all_sub = false; break; }
        }
        if (all_sub && has_out_kernel(adj, m)) ok[m] = 1;
    }
    for (int m = 0; m <= full; ++m)
        if (ok[m] && ok[full ^ m]) return true;
    return false;
}

bool is_sf(const vector<int>& adj) {
    int n = (int)adj.size();
    int in_mask = 0;
    for (int u = 0; u < n; ++u) in_mask |= adj[u];
    return in_mask == (1 << n) - 1;
}

int main() {
    // Test 1: Start from Paley P7 + v (or N7* + v) and delete edges keeping alpha=2, Delta(D_bar)>=3, non-Two-OKP
    // Actually, let's do SA / hill-climbing on n=8 alpha=2 Delta(D_bar)>=3 SF digraphs to maximize non-Two-OKP and minimize Strong-P / min_cov!
    mt19937 rng(26102);
    int n = 8;
    // Build Paley P7 on {0..6} (QR mod 7 = {1, 2, 4})
    vector<int> p7(7, 0);
    for (int u = 0; u < 7; ++u)
        for (int d : {1, 2, 4})
            p7[u] |= (1 << ((u + d) % 7));

    // Check: start from P7 + v (where v=7 has 3 non-neighbors in P7, say {0,1,2}, and delete 1 edge in P7 keeping alpha=2)
    int found_ntk = 0, found_nsp = 0, found_vc = 0, found_vc_nsp = 0;
    vector<int> sample_nsp;
    for (int trial = 0; trial < 300000; ++trial) {
        vector<int> adj(8, 0);
        for (int u = 0; u < 7; ++u) adj[u] = p7[u];
        // Pick 3 non-neighbors of v=7 (forming a clique in P7, automatic since P7 is tournament)
        int d = 3 + (rng() % 2); // 3 or 4
        int non7 = 0;
        while (__builtin_popcount(non7) < d) non7 |= (1 << (rng() % 7));
        // Orient remaining edges between 7 and {0..6}\non7
        for (int u = 0; u < 7; ++u) {
            if ((non7 >> u) & 1) continue;
            int r = rng() % 2;
            if (r == 0) adj[7] |= (1 << u);
            else adj[u] |= (1 << 7);
        }
        // Delete 1 or 2 edges inside {0..6} NOT both in non7 (so alpha stays 2!)
        int del = 1 + (rng() % 2);
        for (int k = 0; k < del; ++k) {
            int u = rng() % 7, v = rng() % 7;
            if (u == v) continue;
            if (((non7 >> u) & 1) && ((non7 >> v) & 1)) continue;
            // also check no triangle in non-edges
            // simple check: delete edge (u,v)
            adj[u] &= ~(1 << v);
            adj[v] &= ~(1 << u);
        }
        // Flip a few random arcs in {0..6}
        int flips = rng() % 4;
        for (int k = 0; k < flips; ++k) {
            int u = rng() % 7, v = rng() % 7;
            if (u == v) continue;
            bool uv = (adj[u] >> v) & 1, vu = (adj[v] >> u) & 1;
            if (uv && !vu) { adj[u] &= ~(1 << v); adj[v] |= (1 << u); }
            else if (vu && !uv) { adj[v] &= ~(1 << u); adj[u] |= (1 << v); }
        }
        // Verify alpha(D) == 2
        bool a3 = false;
        for (int a = 0; a < 8 && !a3; ++a)
            for (int b = a + 1; b < 8 && !a3; ++b) {
                if (((adj[a] >> b) & 1) || ((adj[b] >> a) & 1)) continue;
                for (int c = b + 1; c < 8; ++c) {
                    if (!((adj[a] >> c) & 1) && !((adj[c] >> a) & 1) &&
                        !((adj[b] >> c) & 1) && !((adj[c] >> b) & 1)) {
                        a3 = true; break;
                    }
                }
            }
        if (a3) continue;
        if (!is_sf(adj)) continue;
        if (is_two_okp(adj)) continue;
        found_ntk++;

        // Check vertex-criticality
        bool vc = true;
        for (int skip = 0; skip < 8; ++skip) {
            vector<int> sub(7, 0);
            for (int u = 0; u < 8; ++u) {
                if (u == skip) continue;
                int nu = u < skip ? u : u - 1;
                for (int v = 0; v < 8; ++v) {
                    if (v == skip) continue;
                    int nv = v < skip ? v : v - 1;
                    if ((adj[u] >> v) & 1) sub[nu] |= (1 << nv);
                }
            }
            if (!is_two_okp(sub)) { vc = false; break; }
        }
        if (vc) found_vc++;

        auto qks = get_qks(adj);
        if (!has_strong_p(adj, qks)) {
            found_nsp++;
            if (vc) {
                found_vc_nsp++;
                if (sample_nsp.empty()) sample_nsp = adj;
            }
        }
    }
    cout << "Targeted P7-perturbed alpha=2 Delta(D_bar)>=3 SF n=8:\n";
    cout << "  non_twokp=" << found_ntk << ", vc=" << found_vc
         << ", non_sp=" << found_nsp << ", vc_non_sp=" << found_vc_nsp << "\n";
    if (!sample_nsp.empty()) {
        cout << "  sample vc_non_sp = [";
        for (int i = 0; i < 8; ++i) cout << sample_nsp[i] << (i + 1 < 8 ? ", " : "]\n");
    }
    return 0;
}
