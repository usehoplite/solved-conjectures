#include <bits/stdc++.h>
using namespace std;

// Test Strong Theorem 2C on cographs G (n up to 10) with digons:
// For ANY nonempty B* <= V(G) with B* cap Z(G) = empty,
// do there ALWAYS exist disjoint Q* in Q(G[B*]) and Q in Q(G)?
struct Digraph {
    int n;
    uint32_t out[16], in[16];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    void all_qks(uint32_t mask, vector<uint32_t>& qks) const {
        qks.clear();
        uint32_t reach2[16];
        for (int u = 0; u < n; u++) {
            if (!((mask >> u) & 1)) continue;
            uint32_t n1 = out[u] & mask;
            uint32_t n2 = (1u << u) | n1;
            uint32_t m = n1;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; n2 |= (out[w] & mask); }
            reach2[u] = n2;
        }
        function<void(uint32_t, uint32_t, uint32_t)> dfs = [&](uint32_t S, uint32_t cand, uint32_t n2m) {
            if (n2m == mask) qks.push_back(S);
            uint32_t c = cand;
            while (c) {
                int u = __builtin_ctz(c); c &= c - 1;
                dfs(S | (1u << u), c & ~(out[u] | in[u]), n2m | reach2[u]);
            }
        };
        dfs(0, mask, 0);
    }
};

void gen_cograph_edges(int l, int r, uint32_t adj[16], mt19937& rng) {
    if (r - l <= 1) return;
    int mid = l + 1 + rng() % (r - l - 1);
    gen_cograph_edges(l, mid, adj, rng);
    gen_cograph_edges(mid, r, adj, rng);
    if (rng() & 1) {
        for (int i = l; i < mid; i++)
            for (int j = mid; j < r; j++) {
                adj[i] |= (1u << j); adj[j] |= (1u << i);
            }
    }
}

int main() {
    mt19937 rng(2026);
    int tested = 0, fails = 0;
    for (int trial = 0; trial < 30000; trial++) {
        int n = 4 + rng() % 6; // 4..9
        uint32_t adj[16] = {0};
        gen_cograph_edges(0, n, adj, rng);
        Digraph G(n);
        bool digons = (trial % 2 == 1);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if ((adj[i] >> j) & 1) {
                    int r = rng() % (digons ? 5 : 2);
                    if (r == 0 || (digons && r == 1)) G.add_arc(i, j);
                    else if (r == 1 || (digons && r < 4)) G.add_arc(j, i);
                    else { G.add_arc(i, j); G.add_arc(j, i); }
                }
        uint32_t non_src = 0;
        for (int i = 0; i < n; i++) if (G.in[i] != 0) non_src |= (1u << i);
        if (non_src == 0) continue;
        vector<uint32_t> qG;
        G.all_qks((1u << n) - 1u, qG);
        // Test 3 random nonempty subsets B* <= non_src (including non_src itself!)
        for (int t = 0; t < 3; t++) {
            uint32_t B = (t == 0) ? non_src : 0;
            if (t > 0) {
                for (int i = 0; i < n; i++)
                    if (((non_src >> i) & 1) && (rng() & 1)) B |= (1u << i);
                if (B == 0) B = non_src & -non_src;
            }
            tested++;
            vector<uint32_t> qB;
            G.all_qks(B, qB);
            bool ok = false;
            for (uint32_t a : qB) {
                for (uint32_t b : qG) if ((a & b) == 0) { ok = true; break; }
                if (ok) break;
            }
            if (!ok) {
                fails++;
                cout << "COUNTEREXAMPLE TO STRONG THM 2C! n=" << n << " B=" << bitset<10>(B) << "\n";
                cout << "  arcs: ";
                for (int u = 0; u < n; u++)
                    for (int v = 0; v < n; v++)
                        if ((G.out[u] >> v) & 1) cout << u << "->" << v << " ";
                cout << "\n";
                return 0;
            }
        }
    }
    cout << "Strong Thm 2C on cographs (n=4..9, incl. digons): tested=" << tested << ", fails=" << fails << "\n";
    return 0;
}
