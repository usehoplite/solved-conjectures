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

uint32_t nplus_closed(const Digraph &D, uint32_t S) {
    uint32_t res = S;
    for (uint32_t x = S; x; x &= x - 1) res |= D.out[__builtin_ctz(x)];
    return res;
}
uint32_t npp_closed(const Digraph &D, uint32_t S) {
    uint32_t n1 = nplus_closed(D, S);
    uint32_t n2 = n1;
    for (uint32_t x = n1; x; x &= x - 1) n2 |= D.out[__builtin_ctz(x)];
    return n2;
}

bool has_mcomp_at(const Digraph &D, int u) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t n2_u = npp_closed(D, 1u << u);
    uint32_t Bu = D.in[u] & ~n2_u;
    uint32_t Mu = full & ~((1u << u) | D.adj[u]);
    if (Mu == 0) return Bu == 0;
    bool found = false;
    function<void(uint32_t, uint32_t, uint32_t)> rec = [&](uint32_t cand, uint32_t cur_q, uint32_t cur_npp) {
        if (found) return;
        if (cur_npp == Mu) {
            if ((Bu & ~npp_closed(D, cur_q)) == 0) { found = true; return; }
            if (cand == 0) return;
            int v = __builtin_ctz(cand);
            uint32_t rem_cand = cand & ~(1u << v);
            rec(rem_cand & ~D.adj[v], cur_q | (1u << v), cur_npp);
            if (!found) rec(rem_cand, cur_q, cur_npp);
            return;
        }
        uint32_t rem = Mu & ~cur_npp;
        int best_cnt = 100; uint32_t best_doms = 0;
        for (uint32_t r = rem; r; r &= r - 1) {
            int v = __builtin_ctz(r);
            uint32_t in_v = D.in[v] & Mu;
            uint32_t doms = (1u << v) | in_v;
            for (uint32_t c = cand & ~doms; c; c &= c - 1) {
                int w = __builtin_ctz(c);
                if (D.out[w] & in_v) doms |= (1u << w);
            }
            doms &= cand;
            int cnt = __builtin_popcount(doms);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_doms = doms; if (cnt == 1) break; }
        }
        uint32_t next_cand = cand;
        for (uint32_t d = best_doms; d; d &= d - 1) {
            int w = __builtin_ctz(d);
            uint32_t n1 = (D.out[w] & Mu) | (1u << w);
            uint32_t n2 = n1;
            for (uint32_t x = D.out[w] & Mu; x; x &= x - 1) n2 |= (D.out[__builtin_ctz(x)] & Mu);
            rec(next_cand & ~((1u << w) | D.adj[w]), cur_q | (1u << w), cur_npp | n2);
            if (found) return;
            next_cand &= ~(1u << w);
        }
    };
    rec(Mu, 0, 0);
    return found;
}

int main() {
    mt19937 rng(77777);
    uniform_real_distribution<double> U(0, 1);

    // Generate random source-free girth >= 4 digraphs (n=8..14)
    int tested_g4 = 0, fail_minB_g4 = 0, fail_any_g4 = 0;
    for (int t = 0; t < 20000; t++) {
        int n = 8 + (t % 7);
        Digraph D(n);
        vector<pair<int,int>> arcs;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j) arcs.push_back({i, j});
        shuffle(arcs.begin(), arcs.end(), rng);
        double p = 0.25 + 0.55 * ((t / 7) % 4) / 3.0;
        for (auto [u, v] : arcs) {
            if (U(rng) > p) continue;
            // Check adding u->v doesn't create digon or directed 3-cycle
            if ((D.out[v] >> u) & 1) continue;
            if ((D.out[v] & D.in[u]) != 0) continue;
            D.add_arc(u, v);
        }
        bool sf = true;
        for (int i = 0; i < n; i++) if (D.in[i] == 0) { sf = false; break; }
        if (!sf) continue;
        tested_g4++;

        int u_minB = 0, best_B = 100;
        int valid_u = 0;
        for (int u = 0; u < n; u++) {
            int b = __builtin_popcount(D.in[u] & ~npp_closed(D, 1u << u));
            if (b < best_B) { best_B = b; u_minB = u; }
            if (has_mcomp_at(D, u)) valid_u++;
        }
        if (!has_mcomp_at(D, u_minB)) fail_minB_g4++;
        if (valid_u == 0) {
            fail_any_g4++;
            cout << "FOUND EMPTY M-COMP GIRTH>=4! n=" << n << endl;
            for (int i = 0; i < n; i++) {
                cout << "  " << i << ":";
                for (int j = 0; j < n; j++) if ((D.out[i] >> j) & 1) cout << " " << j;
                cout << endl;
            }
            break;
        }
    }
    cout << "Source-free girth>=4 tested: " << tested_g4
         << ", fail_minB=" << fail_minB_g4 << ", fail_any=" << fail_any_g4 << endl;

    // Also test SA specifically maximizing number of vertices u with !has_mcomp_at(D, u) on girth>=4 (n=8..14)!
    for (int n : {8, 9, 10, 11, 12, 14}) {
        int best_invalid = 0;
        Digraph best_D(n);
        for (int restart = 0; restart < 100; restart++) {
            Digraph D(n);
            vector<pair<int,int>> arcs;
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j) arcs.push_back({i, j});
            shuffle(arcs.begin(), arcs.end(), rng);
            for (auto [u, v] : arcs) {
                if ((D.out[v] >> u) & 1) continue;
                if ((D.out[v] & D.in[u]) != 0) continue;
                if (U(rng) < 0.45) D.add_arc(u, v);
            }
            auto score = [&](const Digraph &G) {
                int inv = 0;
                for (int u = 0; u < G.n; u++) if (!has_mcomp_at(G, u)) inv++;
                return inv;
            };
            int cur = score(D);
            if (cur > best_invalid) { best_invalid = cur; best_D = D; }
            for (int step = 0; step < 300 && best_invalid < n; step++) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if ((D2.out[u] >> v) & 1) {
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    if (!((D2.out[v] >> u) & 1)) { D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u); }
                } else {
                    if ((D2.out[v] >> u) & 1) continue;
                    if ((D2.out[v] & D2.in[u]) != 0) continue;
                    D2.add_arc(u, v);
                }
                int val2 = score(D2);
                if (val2 > best_invalid) { best_invalid = val2; best_D = D2; }
                double T = max(0.05, 1.5 * (1.0 - step / 300.0));
                if (val2 >= cur || U(rng) < exp((val2 - cur) / T)) { D = D2; cur = val2; }
            }
            if (best_invalid == n) break;
        }
        cout << "Girth>=4 SA n=" << n << ": max_invalid_seeds=" << best_invalid << "/" << n << endl;
        if (best_invalid == n) {
            cout << "FOUND EMPTY M-COMP! n=" << n << endl;
            for (int i = 0; i < n; i++) {
                cout << "  " << i << ":";
                for (int j = 0; j < n; j++) if ((best_D.out[i] >> j) & 1) cout << " " << j;
                cout << endl;
            }
        }
    }
    return 0;
}
