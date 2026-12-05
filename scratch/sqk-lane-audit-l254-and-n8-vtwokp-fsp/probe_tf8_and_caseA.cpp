#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>
#include <set>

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
    int n = (int)adj.size(), in_mask = 0;
    for (int u = 0; u < n; ++u) in_mask |= adj[u];
    return in_mask == (1 << n) - 1;
}

// Check if a given triangle-free complement graph G on 8 vertices can EVER have a non-Two-OKP orientation
// Actually, test if G has an independent set? Wait: we know for any D, if G has a bipartition into two graphs
// whose complements have... wait: let's just test random orientations of each non-isomorphic triangle-free G with Delta>=3!
// First, let's generate all non-isomorphic triangle-free graphs on 8 vertices with Delta>=3 and not a star!
// Even faster: count by number of edges!

int main() {
    // Part 1: Probe {v} + Two-KP SF digraphs on n=7,8,9 for non-Strong-P instances!
    // Build a Two-KP digraph H on n-1 vertices by partitioning into two acyclic (or odd-cycle-free) sets K1, K2,
    // then add v with arbitrary arcs!
    mt19937 rng(26103);
    for (int n : {7, 8, 9}) {
        int total_sf = 0, non_sp = 0, case_a_non_sp = 0;
        vector<int> first_nsp;
        for (int trial = 0; trial < 20000; ++trial) {
            int h = n - 1;
            int k1 = h / 2;
            // K1 = [0..k1-1] acyclic (upper triangular) + random digons? Keep K1, K2 acyclic (definitely OKP!)
            vector<int> adj(n, 0);
            // Random edges inside K1 (acyclic: i -> j for i < j, with prob 0.7)
            for (int i = 0; i < k1; ++i)
                for (int j = i + 1; j < k1; ++j)
                    if (rng() % 10 < 7) adj[i] |= (1 << j);
            // Random edges inside K2 (acyclic: i -> j for i < j, with prob 0.7)
            for (int i = k1; i < h; ++i)
                for (int j = i + 1; j < h; ++j)
                    if (rng() % 10 < 7) adj[i] |= (1 << j);
            // Arbitrary arcs between K1 and K2
            for (int i = 0; i < k1; ++i)
                for (int j = k1; j < h; ++j) {
                    int r = rng() % 4;
                    if (r & 1) adj[i] |= (1 << j);
                    if (r & 2) adj[j] |= (1 << i);
                }
            // Arbitrary arcs between v = h and H
            for (int i = 0; i < h; ++i) {
                int r = rng() % 4;
                if (r & 1) adj[h] |= (1 << i);
                if (r & 2) adj[i] |= (1 << h);
            }
            if (!is_sf(adj)) continue;
            total_sf++;
            auto qks = get_qks(adj);
            if (!has_strong_p(adj, qks)) {
                non_sp++;
                if (first_nsp.empty()) first_nsp = adj;
            }
        }
        cout << "{v}+Two-KP (acyclic+acyclic) n=" << n << ": SF=" << total_sf << ", non-SP=" << non_sp << "\n";
        if (!first_nsp.empty()) {
            cout << "  first non-SP adj = [";
            for (int i = 0; i < n; ++i) cout << first_nsp[i] << (i + 1 < n ? ", " : "]\n");
        }
    }

    // Part 2: Check ALL 1200+ vertex-critical non-Two-OKP n=8 digraphs with alpha=2,
    // and ALSO test random non-P7-based alpha=2, Delta>=3, non-Two-OKP n=8 digraphs using SA!
    // Specifically, hill-climb on oriented n=8 alpha=2 Delta>=3 to find ANY vc non-Two-OKP that is non-SP!
    int sa_vc = 0, sa_vc_nsp = 0;
    for (int restart = 0; restart < 2000; ++restart) {
        // Start from a random tournament on 8 vertices, delete 4 edges forming K_{1,3} + 1 disjoint edge (triangle-free, Delta=3)
        vector<int> adj(8, 0);
        for (int u = 0; u < 8; ++u)
            for (int v = u + 1; v < 8; ++v)
                if (rng() & 1) adj[u] |= (1 << v);
                else adj[v] |= (1 << u);
        // Non-edges: (0,1),(0,2),(0,3) and (4,5)
        int ne[4][2] = {{0,1},{0,2},{0,3},{4,5}};
        for (auto& e : ne) {
            adj[e[0]] &= ~(1 << e[1]);
            adj[e[1]] &= ~(1 << e[0]);
        }
        if (!is_sf(adj)) continue;
        if (is_two_okp(adj)) continue;
        // Check vc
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
        if (vc) {
            sa_vc++;
            auto qks = get_qks(adj);
            if (!has_strong_p(adj, qks)) sa_vc_nsp++;
        }
    }
    cout << "K1,3 + K2 non-edge graph random tournaments (2000): vc_non_twokp=" << sa_vc << ", vc_non_sp=" << sa_vc_nsp << "\n";
    return 0;
}
