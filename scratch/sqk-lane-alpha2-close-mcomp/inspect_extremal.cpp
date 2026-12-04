#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[20], in[20], adj[20];
    Digraph(int n=0) : n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); memset(adj, 0, sizeof(adj)); }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        adj[u] |= (1u << v); adj[v] |= (1u << u);
    }
};

// Return list of (u, Q) pairs in M-Completion(D)
vector<pair<int, uint32_t>> list_mcomp(const Digraph &D, int cap = 50) {
    uint32_t full = (1u << D.n) - 1;
    vector<pair<int, uint32_t>> res;
    for (int u = 0; u < D.n && (int)res.size() < cap; u++) {
        uint32_t n1_u = (1u << u) | D.out[u];
        uint32_t n2_u = n1_u;
        for (uint32_t x = n1_u; x; x &= x - 1) n2_u |= D.out[__builtin_ctz(x)];
        uint32_t Bu = D.in[u] & ~n2_u;
        uint32_t Mu = full & ~((1u << u) | D.adj[u]);
        if (Mu == 0) {
            if (Bu == 0) res.push_back({u, 1u << u});
            continue;
        }
        function<void(uint32_t, uint32_t, uint32_t)> rec = [&](uint32_t cand, uint32_t cur_q, uint32_t cur_npp) {
            if ((int)res.size() >= cap) return;
            if (cur_npp == Mu) {
                uint32_t n1 = cur_q;
                for (uint32_t x = cur_q; x; x &= x - 1) n1 |= D.out[__builtin_ctz(x)];
                uint32_t n2 = n1;
                for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
                if ((Bu & ~n2) == 0) {
                    res.push_back({u, cur_q | (1u << u)});
                    if ((int)res.size() >= cap) return;
                }
                if (cand == 0) return;
                int v = __builtin_ctz(cand);
                uint32_t rem_cand = cand & ~(1u << v);
                rec(rem_cand & ~D.adj[v], cur_q | (1u << v), cur_npp);
                rec(rem_cand, cur_q, cur_npp);
                return;
            }
            uint32_t rem = Mu & ~cur_npp;
            int best_cnt = 100; uint32_t best_doms = 0;
            for (uint32_t r = rem; r; r &= r - 1) {
                int v = __builtin_ctz(r);
                uint32_t in_v = D.in[v] & Mu;
                uint32_t doms = (1u << v) | in_v;
                uint32_t c2 = cand & ~doms;
                for (uint32_t c = c2; c; c &= c - 1) {
                    int w = __builtin_ctz(c);
                    if (D.out[w] & in_v) doms |= (1u << w);
                }
                doms &= cand;
                int cnum = __builtin_popcount(doms);
                if (cnum == 0) return;
                if (cnum < best_cnt) { best_cnt = cnum; best_doms = doms; if (cnum == 1) break; }
            }
            uint32_t next_cand = cand;
            for (uint32_t d = best_doms; d; d &= d - 1) {
                int w = __builtin_ctz(d);
                uint32_t n1 = (D.out[w] & Mu) | (1u << w);
                uint32_t n2 = n1;
                for (uint32_t x = D.out[w] & Mu; x; x &= x - 1) n2 |= (D.out[__builtin_ctz(x)] & Mu);
                rec(next_cand & ~((1u << w) | D.adj[w]), cur_q | (1u << w), cur_npp | n2);
                if ((int)res.size() >= cap) return;
                next_cand &= ~(1u << w);
            }
        };
        rec(Mu, 0, 0);
    }
    return res;
}

int main() {
    mt19937 rng(424242);
    uniform_real_distribution<double> U(0, 1);
    // Find a few n=6 and n=7 oriented digraphs with |M-Completion| == 1 and NO sources!
    for (int n : {6, 7, 8}) {
        int found = 0;
        for (int restart = 0; restart < 300 && found < 2; restart++) {
            Digraph D(n);
            double p = 0.25 + 0.5 * (restart % 5) / 4.0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (U(rng) < p) {
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
            auto score = [&](const Digraph &G) {
                // Penalize sources heavily so we find source-free min_mcomp!
                int srcs = 0;
                for (int i = 0; i < G.n; i++) if (G.in[i] == 0) srcs++;
                return (int)list_mcomp(G, 30).size() + 10 * srcs;
            };
            int cur = score(D);
            for (int step = 0; step < 600 && cur > 0; step++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int st = ((D2.out[u] >> v) & 1) ? 1 : (((D2.out[v] >> u) & 1) ? 2 : 0);
                int nst = (st + 1 + (rng() % 2)) % 3;
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                if (nst == 1) D2.add_arc(u, v);
                else if (nst == 2) D2.add_arc(v, u);
                int val2 = score(D2);
                double T = max(0.05, 2.0 * (1.0 - step / 600.0));
                if (val2 <= cur || U(rng) < exp((cur - val2) / T)) {
                    D = D2; cur = val2;
                }
            }
            if (cur <= 1) {
                found++;
                auto mc = list_mcomp(D, 30);
                cout << "=== n=" << n << " source-free |M-Comp|=" << mc.size() << " ===" << endl;
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << " (d-=" << __builtin_popcount(D.in[i]) << ", d+=" << __builtin_popcount(D.out[i]) << "):";
                    for (int j = 0; j < n; j++) if ((D.out[i] >> j) & 1) cout << " " << j;
                    cout << endl;
                }
                for (auto [u, q] : mc) {
                    cout << "  M-Comp pair: u=" << u << " Q={";
                    for (int j = 0; j < n; j++) if ((q >> j) & 1) cout << j << " ";
                    cout << "}" << endl;
                }
            }
        }
    }
    return 0;
}
