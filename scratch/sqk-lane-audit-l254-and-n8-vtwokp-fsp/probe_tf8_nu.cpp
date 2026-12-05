#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <set>
#include <map>

using namespace std;

uint64_t canon_graph(int n, const vector<int>& adj) {
    vector<int> p(n), deg(n);
    for (int i = 0; i < n; ++i) { p[i] = i; deg[i] = __builtin_popcount(adj[i]); }
    sort(p.begin(), p.end(), [&](int a, int b) { return deg[a] < deg[b]; });
    vector<pair<int,int>> blocks;
    for (int i = 0; i < n; ) {
        int j = i;
        while (j < n && deg[p[j]] == deg[p[i]]) j++;
        blocks.push_back({i, j});
        i = j;
    }
    uint64_t best = ~0ULL;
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
        do { self(self, b + 1); } while (next_permutation(p.begin() + l, p.begin() + r));
    };
    dfs(dfs, 0);
    return best;
}

// Check if induced subgraph of D = complement(G) on mask is AUTOMATICALLY OKP for ALL orientations!
// A sufficient condition (for ALL orientations of D[mask]):
// 1. |mask| <= 2
// 2. D[mask] is bipartite <=> G[mask] is a union of two cliques (since G is triangle-free, cliques have size <= 2,
//    so G[mask] has a partition into two cliques <=> |mask|<=2, or |mask|=3 with >=1 edge in G, or |mask|=4 with 2 disjoint edges in G!)
// 3. More generally, D[mask] has NO triangle (so no C3, and no K4*)!
//    Wait: if D[mask] is triangle-free, can D[mask] still have a C5? Yes, if |mask|>=5!
//    For |mask| <= 4: D[mask] is ALWAYS OKP iff D[mask] has NO triangle (i.e. alpha(G[mask]) <= 2)!
//    CHECK THAT: on <= 4 vertices, the ONLY minimal non-OKP digraphs are C3 (triangle in D) and K4* (K4 in D)!
//    So if D[mask] has NO triangle (i.e., G[mask] has NO independent set of size 3), then D[mask] is ALWAYS OKP!
//    WAIT A SECOND! Is that true for |mask| = 3 and 4?!
//    YES!! On 3 vertices, only C3 is non-OKP (needs a triangle in D).
//    On 4 vertices, every non-OKP has either C3 or K4* (both need a triangle in D!).
//    So for |mask| <= 4: if alpha(G[mask]) <= 2, then D[mask] is ALWAYS OKP for EVERY orientation (even with digons)!
//    AND what about |mask| = 5? If D[mask] is bipartite (i.e. G[mask] is union of two cliques, impossible for |mask|=5 since G is triangle-free),
//    or if D[mask] has no odd cycle at all (e.g. bipartite).
bool forced_okp_sub(const vector<int>& g, int mask) {
    int sz = __builtin_popcount(mask);
    if (sz <= 2) return true;
    if (sz <= 4) {
        // check if G[mask] has an independent set of size 3 (triangle in D[mask])
        vector<int> vs;
        for (int u = 0; u < 8; ++u) if ((mask >> u) & 1) vs.push_back(u);
        for (int i = 0; i < sz; ++i)
            for (int j = i + 1; j < sz; ++j) {
                if ((g[vs[i]] >> vs[j]) & 1) continue;
                for (int k = j + 1; k < sz; ++k) {
                    if (!((g[vs[i]] >> vs[k]) & 1) && !((g[vs[j]] >> vs[k]) & 1))
                        return false; // triangle in D[mask]
                }
            }
        return true; // NO triangle in D[mask] => ALWAYS OKP!
    }
    return false;
}

int main() {
    vector<vector<int>> graphs = { vector<int>(1, 0) };
    for (int n = 2; n <= 8; ++n) {
        set<uint64_t> seen;
        vector<vector<int>> next_g;
        for (auto& g : graphs) {
            for (int mask = 0; mask < (1 << (n - 1)); ++mask) {
                bool indep = true;
                for (int u = 0; u < n - 1; ++u)
                    if (((mask >> u) & 1) && (g[u] & mask)) { indep = false; break; }
                if (!indep) continue;
                vector<int> ng(n, 0);
                for (int u = 0; u < n - 1; ++u) {
                    ng[u] = g[u];
                    if ((mask >> u) & 1) { ng[u] |= (1 << (n - 1)); ng[n - 1] |= (1 << u); }
                }
                if (seen.insert(canon_graph(n, ng)).second) next_g.push_back(ng);
            }
        }
        graphs = move(next_g);
    }

    int d3_nonstar = 0, forced_twokp = 0, surviving = 0;
    map<int, int> surv_by_maxd, surv_by_edges;
    for (auto& g : graphs) {
        int maxd = 0, edges = 0;
        for (int u = 0; u < 8; ++u) {
            int d = __builtin_popcount(g[u]);
            maxd = max(maxd, d);
            edges += d;
        }
        edges /= 2;
        if (maxd < 3) continue;
        bool is_star = false;
        for (int u = 0; u < 8; ++u) if (__builtin_popcount(g[u]) == edges) is_star = true;
        if (is_star) continue;
        d3_nonstar++;

        // Check if there exists a 4+4 partition where BOTH halves have forced_okp_sub!
        bool forced = false;
        for (int m = 0; m < 256; ++m) {
            if (__builtin_popcount(m) != 4) continue;
            if (forced_okp_sub(g, m) && forced_okp_sub(g, 255 ^ m)) {
                forced = true; break;
            }
        }
        if (forced) forced_twokp++;
        else {
            surviving++;
            surv_by_maxd[maxd]++;
            surv_by_edges[edges]++;
        }
    }
    cout << "Delta>=3 non-star: " << d3_nonstar << ", forced Two-OKP (4+4 triangle-free): " << forced_twokp
         << ", surviving: " << surviving << "\n";
    cout << "Surviving by maxd:\n";
    for (auto& [d, c] : surv_by_maxd) cout << "  Delta=" << d << ": " << c << "\n";
    cout << "Surviving by edges:\n";
    for (auto& [e, c] : surv_by_edges) cout << "  e=" << e << ": " << c << "\n";
    return 0;
}
