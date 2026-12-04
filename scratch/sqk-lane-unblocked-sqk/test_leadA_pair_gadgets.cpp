// Test pair-in-neighborhood unblocked gadgets for Lead A (iterated peeling Delta*)
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

struct DigraphGen {
    int n;
    vector<vector<int>> out, in;
    DigraphGen(int n_) : n(n_), out(n_), in(n_) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        for (int x : out[u]) if (x == v) return;
        out[u].push_back(v);
        in[v].push_back(u);
    }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v].empty()) return false;
        return true;
    }
    bool is_unblocked() const {
        vector<int> vis(n, -1);
        for (int v = 0; v < n; ++v) {
            vis[v] = v;
            for (int u : out[v]) {
                vis[u] = v;
                for (int w : out[u]) vis[w] = v;
            }
            for (int u : in[v]) if (vis[u] != v) return false;
        }
        return true;
    }
    pair<int, int> singleton_deficit(int s) const {
        vector<int> inX(n, 0), inNpp(n, 0), inU(n, 0), inA(n, 0), inH(n, 0);
        inX[s] = 1; inNpp[s] = 1;
        for (int u : out[s]) {
            inX[u] = 1; inNpp[u] = 1;
            for (int w : out[u]) inNpp[w] = 1;
        }
        for (int u : in[s]) inX[u] = 1;

        int cntX = 0, cntU = 0, cntA = 0, cntI = 0;
        for (int v = 0; v < n; ++v) if (inX[v]) ++cntX;
        for (int v = 0; v < n; ++v) {
            if (inX[v]) continue;
            bool src = true;
            for (int u : in[v]) if (!inX[u]) { src = false; break; }
            if (src && !inNpp[v]) { inU[v] = 1; ++cntU; }
        }
        for (int v = 0; v < n; ++v) {
            if (!inU[v]) continue;
            for (int w : out[v]) if (!inX[w] && !inU[w] && !inA[w]) { inA[w] = 1; ++cntA; }
        }
        for (int v = 0; v < n; ++v) if (!inX[v] && !inU[v] && !inA[v]) inH[v] = 1;
        vector<int> iso;
        for (int v = 0; v < n; ++v) {
            if (!inH[v]) continue;
            bool hi = false, ho = false;
            for (int u : in[v]) if (inH[u]) { hi = true; break; }
            for (int w : out[v]) if (inH[w]) { ho = true; break; }
            if (!hi && !ho) { iso.push_back(v); ++cntI; }
        }
        for (int v : iso) inH[v] = 0;

        int d1 = 2 - cntX + cntU - cntA - cntI;
        int ds = d1;
        while (true) {
            bool ch = true;
            while (ch) {
                ch = false;
                for (int v = 0; v < n; ++v) {
                    if (!inH[v]) continue;
                    bool hi = false, ho = false;
                    for (int u : in[v]) if (inH[u]) { hi = true; break; }
                    for (int w : out[v]) if (inH[w]) { ho = true; break; }
                    if (!hi && !ho) { inH[v] = 0; ds -= 1; ch = true; }
                }
            }
            int best_b = -1, best_deg = -1;
            for (int v = 0; v < n; ++v) {
                if (!inH[v]) continue;
                bool hi = false;
                for (int u : in[v]) if (inH[u]) { hi = true; break; }
                if (!hi) {
                    int deg = 0;
                    for (int w : out[v]) if (inH[w]) ++deg;
                    if (deg > best_deg) { best_deg = deg; best_b = v; }
                }
            }
            if (best_b == -1) break;
            vector<int> rem; rem.push_back(best_b);
            for (int w : out[best_b]) if (inH[w]) rem.push_back(w);
            for (int x : rem) inH[x] = 0;
            ds += 1 - best_deg;
        }
        return {d1, ds};
    }
};

int main() {
    cout << "=== LEAD A: PAIR-IN-NEIGHBORHOOD UNBLOCKED GADGETS ===\n";
    // Construction: Base circulant H = C_m(J) where J is unblocked (every -j in J+J).
    // For each vertex i in Z_m, attach r twin vertices B_i whose in-neighborhood is
    // a subset P_i subseteq N^-_H(i) of size 2 (say {i - j1, i - j2}),
    // and whose out-neighborhood is a single vertex a_{i + c} such that
    // a_{i + c} -> P_i (so B_i is unblocked!) AND i -> (i+c) in H? Wait: we also need
    // a_{i+c} to be unblocked: B_i -> a_{i+c}, so we need a_{i+c} -> P_i -> B_i!
    // YES!! If a_{i+c} -> x for all x in P_i, then:
    //   - B_i -> a_{i+c} -> P_i => B_i is 100% unblocked!
    //   - a_{i+c} -> P_i -> B_i => a_{i+c} is 100% unblocked!
    //   - P_i's in-neighborhood didn't change => STILL 100% unblocked!
    // WHOA!! CHECK THAT!!
    // Take ANY base unblocked circulant H = C_m(J) and ANY subset P_0 subseteq N^+_H(0) of size >= 1!
    // Attach r twins B_i with N^-(B_i) = i + P_0 (subset of N^+_H(i)) and N^+(B_i) = {i}!
    // WAIT A SECOND!!
    // Check unblockedness of that universal construction:
    //   - For b in B_i: N^-(b) = i + P_0. Since b -> i -> (i + P_0), b is 100% UNBLOCKED!
    //   - For i in H: N^-(i) gained B_i. Since i -> (i + P_0) -> B_i, i is 100% UNBLOCKED!
    //   - For x in i + P_0: N^-(x) didn't change!
    // SO FOR *ANY* UNBLOCKED H AND *ANY* NONEMPTY P_0 <= N^+_H(0), THIS IS 100% UNBLOCKED!!
    // Let's sweep ALL circulants H = C_m(J) (m = 7..21) and ALL subsets P_0 <= N^+_H(0) of size 1, 2, 3!

    int found = 0;
    vector<pair<int, vector<int>>> bases = {
        {7, {1, 2, 4}},
        {9, {1, 4, 7}},
        {11, {1, 3, 4, 5, 9}},
        {12, {1, 4, 7, 10}},
        {13, {1, 3, 4, 9, 10, 12}},
        {13, {1, 2, 3, 5, 6, 9}}, // non-Paley? check unblocked
        {15, {1, 4, 7, 10, 13}},
        {15, {1, 2, 4, 7, 8, 11}},
        {16, {1, 2, 4, 7, 8, 11, 13}},
        {18, {1, 4, 7, 10, 13, 16}},
        {19, {1, 4, 5, 6, 7, 9, 11, 16, 17}},
        {21, {1, 2, 4, 8, 11, 16}},
        {21, {1, 4, 7, 10, 13, 16, 19}}
    };

    for (auto& [m, J] : bases) {
        // Verify base H is unblocked
        DigraphGen H(m);
        for (int i = 0; i < m; ++i) for (int j : J) H.add_arc(i, (i + j) % m);
        if (!H.is_unblocked()) continue;

        // Test all P_0 subseteq J of size 1 or 2 (and 3 if |J|<=6)
        int k = (int)J.size();
        for (int a = 0; a < k; ++a) {
            for (int b = a; b < k; ++b) {
                vector<int> P0 = (a == b) ? vector<int>{J[a]} : vector<int>{J[a], J[b]};
                for (int r : {4, 6, 8}) {
                    int n = m * (1 + r);
                    DigraphGen D(n);
                    for (int i = 0; i < m; ++i) {
                        for (int j : J) D.add_arc(i, (i + j) % m);
                        for (int t = 0; t < r; ++t) {
                            int v = m + i * r + t;
                            for (int p : P0) D.add_arc((i + p) % m, v);
                            D.add_arc(v, i);
                        }
                    }
                    if (!D.is_unblocked()) continue;
                    // Vertex-transitive on A and on B, so just check v=0 and v=m!
                    auto [d1_a, ds_a] = D.singleton_deficit(0);
                    auto [d1_b, ds_b] = D.singleton_deficit(m);
                    int min_d1 = min(d1_a, d1_b);
                    int min_ds = min(ds_a, ds_b);
                    int thr = 1 - (n % 2);
                    if (min_ds > thr) {
                        ++found;
                        cout << "!!! COUNTEREXAMPLE TO DELTA* ON UNBLOCKED DIGRAPH !!!\n";
                        cout << "  m=" << m << " |J|=" << k << " P0={";
                        for (size_t z = 0; z < P0.size(); ++z) cout << (z ? "," : "") << P0[z];
                        cout << "} r=" << r << " n=" << n << " thr=" << thr
                             << " A=(" << d1_a << "," << ds_a << ") B=(" << d1_b << "," << ds_b << ")\n";
                    } else if (min_ds >= -2 || min_d1 > thr) {
                        cout << "  [near/d1-CE] m=" << m << " |J|=" << k << " P0={";
                        for (size_t z = 0; z < P0.size(); ++z) cout << (z ? "," : "") << P0[z];
                        cout << "} r=" << r << " n=" << n << " thr=" << thr
                             << " A=(" << d1_a << "," << ds_a << ") B=(" << d1_b << "," << ds_b << ")\n";
                    }
                }
            }
        }
    }
    cout << "Total Delta* CEs found in pair-gadget sweep: " << found << "\n";
    return 0;
}
