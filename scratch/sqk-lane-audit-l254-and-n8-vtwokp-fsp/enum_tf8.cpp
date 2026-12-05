#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <set>
#include <map>

using namespace std;

// Generate all non-isomorphic triangle-free graphs on n=8 vertices with Delta>=3 and not a star+isolated
// Use incremental vertex addition (from n=1 to n=8) with canonicalization!
uint64_t canon_graph(int n, const vector<int>& adj) {
    vector<int> p(n);
    for (int i = 0; i < n; ++i) p[i] = i;
    // To be fast for n=8 (40320 perms), sort by degree first, or just use degree-partitioned perms!
    vector<int> deg(n);
    for (int i = 0; i < n; ++i) deg[i] = __builtin_popcount(adj[i]);
    sort(p.begin(), p.end(), [&](int a, int b) { return deg[a] < deg[b]; });
    // Find degree blocks
    vector<pair<int,int>> blocks;
    for (int i = 0; i < n; ) {
        int j = i;
        while (j < n && deg[p[j]] == deg[p[i]]) j++;
        blocks.push_back({i, j});
        i = j;
    }
    uint64_t best = ~0ULL;
    // recursive perm over blocks
    auto dfs = [&](auto&& self, int b) -> void {
        if (b == (int)blocks.size()) {
            uint64_t code = 0;
            int bit = 0;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if ((adj[p[i]] >> p[j]) & 1) code |= (1ULL << bit);
                    bit++;
                }
            if (code < best) best = code;
            return;
        }
        auto [l, r] = blocks[b];
        sort(p.begin() + l, p.begin() + r);
        do {
            self(self, b + 1);
        } while (next_permutation(p.begin() + l, p.begin() + r));
    };
    dfs(dfs, 0);
    return best;
}

int main() {
    vector<vector<int>> graphs = { vector<int>(1, 0) };
    for (int n = 2; n <= 8; ++n) {
        set<uint64_t> seen;
        vector<vector<int>> next_g;
        for (auto& g : graphs) {
            // try adding vertex n-1 connected to any independent set of g
            for (int mask = 0; mask < (1 << (n - 1)); ++mask) {
                bool indep = true;
                for (int u = 0; u < n - 1; ++u) {
                    if (((mask >> u) & 1) && (g[u] & mask)) { indep = false; break; }
                }
                if (!indep) continue;
                vector<int> ng(n, 0);
                for (int u = 0; u < n - 1; ++u) {
                    ng[u] = g[u];
                    if ((mask >> u) & 1) {
                        ng[u] |= (1 << (n - 1));
                        ng[n - 1] |= (1 << u);
                    }
                }
                uint64_t c = canon_graph(n, ng);
                if (seen.insert(c).second) {
                    next_g.push_back(ng);
                }
            }
        }
        graphs = move(next_g);
        cout << "n=" << n << ": " << graphs.size() << " triangle-free graphs\n";
    }

    int delta3 = 0, delta3_nonstar = 0, bipartite_d3 = 0, nonbip_d3 = 0;
    map<int, int> by_edges;
    for (auto& g : graphs) {
        int maxd = 0, edges = 0;
        for (int u = 0; u < 8; ++u) {
            int d = __builtin_popcount(g[u]);
            maxd = max(maxd, d);
            edges += d;
        }
        edges /= 2;
        if (maxd < 3) continue;
        delta3++;
        // check if star + isolated (i.e. vertex cover of size 1: some u hits all edges)
        bool is_star = false;
        for (int u = 0; u < 8; ++u) {
            if (__builtin_popcount(g[u]) == edges) { is_star = true; break; }
        }
        if (is_star) continue;
        delta3_nonstar++;
        by_edges[edges]++;
        // check bipartite
        vector<int> col(8, -1);
        bool bip = true;
        for (int s = 0; s < 8 && bip; ++s) {
            if (col[s] != -1) continue;
            col[s] = 0;
            vector<int> q = {s};
            for (int qi = 0; qi < (int)q.size(); ++qi) {
                int u = q[qi];
                for (int v = 0; v < 8; ++v) if ((g[u] >> v) & 1) {
                    if (col[v] == -1) { col[v] = 1 - col[u]; q.push_back(v); }
                    else if (col[v] == col[u]) bip = false;
                }
            }
        }
        if (bip) bipartite_d3++;
        else nonbip_d3++;
    }
    cout << "Delta>=3: " << delta3 << ", non-star: " << delta3_nonstar
         << " (bipartite=" << bipartite_d3 << ", non-bipartite=" << nonbip_d3 << ")\n";
    cout << "By edge count (non-star Delta>=3):\n";
    for (auto& [e, cnt] : by_edges) cout << "  e=" << e << ": " << cnt << "\n";
    return 0;
}
