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

bool is_sf(const vector<int>& adj) {
    int n = (int)adj.size(), in_mask = 0;
    for (int u = 0; u < n; ++u) in_mask |= adj[u];
    return in_mask == (1 << n) - 1;
}

int main() {
    mt19937 rng(26104);
    for (int n : {7, 8, 9}) {
        int sf = 0, nsp = 0, nsp_nonsemi = 0;
        vector<int> sample_nonsemi;
        for (int trial = 0; trial < 50000; ++trial) {
            int h = n - 1;
            int k1 = h / 2;
            vector<int> adj(n, 0);
            // K1, K2 transitive tournaments (acyclic) with rare non-edges (prob 0.1)
            int non_edge_pct = (trial % 2 == 0) ? 0 : 12;
            for (int i = 0; i < k1; ++i)
                for (int j = i + 1; j < k1; ++j)
                    if ((int)(rng() % 100) >= non_edge_pct) adj[i] |= (1 << j);
            for (int i = k1; i < h; ++i)
                for (int j = i + 1; j < h; ++j)
                    if ((int)(rng() % 100) >= non_edge_pct) adj[i] |= (1 << j);
            // Oriented edges between K1 and K2
            for (int i = 0; i < k1; ++i)
                for (int j = k1; j < h; ++j) {
                    if ((int)(rng() % 100) < non_edge_pct) continue;
                    if (rng() & 1) adj[i] |= (1 << j);
                    else adj[j] |= (1 << i);
                }
            // Oriented edges between v = h and H
            for (int i = 0; i < h; ++i) {
                if ((int)(rng() % 100) < non_edge_pct) continue;
                if (rng() & 1) adj[h] |= (1 << i);
                else adj[i] |= (1 << h);
            }
            if (!is_sf(adj)) continue;
            sf++;
            auto qks = get_qks(adj);
            if (!has_strong_p(adj, qks)) {
                nsp++;
                // check if non-semicomplete
                bool semi = true;
                for (int u = 0; u < n && semi; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (!((adj[u] >> v) & 1) && !((adj[v] >> u) & 1)) { semi = false; break; }
                if (!semi) {
                    nsp_nonsemi++;
                    if (sample_nonsemi.empty()) sample_nonsemi = adj;
                }
            }
        }
        cout << "Oriented/near-tourn {v}+Two-KP n=" << n << ": SF=" << sf
             << ", non-SP=" << nsp << " (non-semi=" << nsp_nonsemi << ")\n";
        if (!sample_nonsemi.empty()) {
            cout << "  sample non-semi non-SP adj = [";
            for (int i = 0; i < n; ++i) cout << sample_nonsemi[i] << (i + 1 < n ? ", " : "]\n");
        }
    }
    return 0;
}
