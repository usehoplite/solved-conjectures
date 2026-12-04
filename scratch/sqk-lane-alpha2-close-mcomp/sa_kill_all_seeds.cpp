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
    mt19937 rng(55555);
    uniform_real_distribution<double> U(0, 1);

    for (int dig : {0, 1}) {
        for (int n : {6, 7, 8, 9, 10, 12}) {
            int min_valid_seeds = n;
            int minB_fails = 0;
            Digraph best_D(n);
            for (int restart = 0; restart < 150; restart++) {
                Digraph D(n);
                // Start with a Hamiltonian cycle so source-free!
                for (int i = 0; i < n; i++) D.add_arc(i, (i + 1) % n);
                double p = 0.15 + 0.55 * (restart % 5) / 4.0;
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++) {
                        if ((D.adj[i] >> j) & 1) continue;
                        if (dig) {
                            if (U(rng) < p) D.add_arc(i, j);
                            if (U(rng) < p) D.add_arc(j, i);
                        } else if (U(rng) < p) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                auto score = [&](const Digraph &G) {
                    int v = 0;
                    for (int u = 0; u < G.n; u++) if (has_mcomp_at(G, u)) v++;
                    return v;
                };
                int cur = score(D);
                if (cur < min_valid_seeds) { min_valid_seeds = cur; best_D = D; }
                for (int step = 0; step < 400 && min_valid_seeds > 0; step++) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (dig) {
                        if (((D2.out[u] >> v) & 1) && __builtin_popcount(D2.in[v]) <= 1) continue;
                        D2.out[u] ^= (1u << v); D2.in[v] ^= (1u << u);
                        if (((D2.out[u] >> v) & 1) || ((D2.out[v] >> u) & 1)) {
                            D2.adj[u] |= (1u << v); D2.adj[v] |= (1u << u);
                        } else {
                            D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                        }
                    } else {
                        int st = ((D2.out[u] >> v) & 1) ? 1 : (((D2.out[v] >> u) & 1) ? 2 : 0);
                        int nst = (st + 1 + (rng() % 2)) % 3;
                        if (st == 1 && __builtin_popcount(D2.in[v]) <= 1) continue;
                        if (st == 2 && __builtin_popcount(D2.in[u]) <= 1) continue;
                        D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                        D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                        D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                        if (nst == 1) D2.add_arc(u, v);
                        else if (nst == 2) D2.add_arc(v, u);
                    }
                    int val2 = score(D2);
                    if (val2 < min_valid_seeds) { min_valid_seeds = val2; best_D = D2; }
                    // Check u_minB
                    int u_minB = 0, bmin = 100;
                    for (int i = 0; i < n; i++) {
                        int b = __builtin_popcount(D2.in[i] & ~npp_closed(D2, 1u << i));
                        if (b < bmin) { bmin = b; u_minB = i; }
                    }
                    if (!has_mcomp_at(D2, u_minB)) minB_fails++;
                    double T = max(0.05, 1.5 * (1.0 - step / 400.0));
                    if (val2 <= cur || U(rng) < exp((cur - val2) / T)) { D = D2; cur = val2; }
                }
                if (min_valid_seeds == 0) break;
            }
            cout << "SF General SA dig=" << dig << " n=" << n
                 << ": min_valid_seeds=" << min_valid_seeds << "/" << n
                 << " (minB_fails=" << minB_fails << ")" << endl;
            if (min_valid_seeds == 0) {
                cout << "FOUND EMPTY M-COMP! dig=" << dig << " n=" << n << endl;
                for (int i = 0; i < n; i++) {
                    cout << "  " << i << ":";
                    for (int j = 0; j < n; j++) if ((best_D.out[i] >> j) & 1) cout << " " << j;
                    cout << endl;
                }
            }
        }
    }
    return 0;
}
