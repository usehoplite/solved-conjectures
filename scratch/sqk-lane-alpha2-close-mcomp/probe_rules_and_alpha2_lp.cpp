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
bool is_qk(const Digraph &D, uint32_t S) {
    uint32_t full = (1u << D.n) - 1;
    for (uint32_t x = S; x; x &= x - 1) if (D.adj[__builtin_ctz(x)] & S) return false;
    return npp_closed(D, S) == full;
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
    mt19937 rng(11111);
    uniform_real_distribution<double> U(0, 1);

    // Part 1: Test which seed u rules always have a valid M-Completion!
    int n_trials = 5000;
    int fail_max_dplus = 0, fail_max_npp = 0, fail_min_B = 0, fail_any = 0;
    int fail_min_n_plus_M = 0;
    for (int t = 0; t < n_trials; t++) {
        int n = 6 + (t % 7);
        Digraph D(n);
        double p = 0.2 + 0.5 * ((t / 7) % 5) / 4.0;
        bool dig = (t % 2 == 1);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if (dig) {
                    if (U(rng) < p) D.add_arc(i, j);
                    if (U(rng) < p) D.add_arc(j, i);
                } else if (U(rng) < p) {
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
            }
        int u_dplus = 0, u_npp = 0, u_minB = 0;
        int best_dp = -1, best_npp = -1, best_B = 100;
        bool any_ok = false;
        for (int u = 0; u < n; u++) {
            int dp = __builtin_popcount(D.out[u]);
            uint32_t n2 = npp_closed(D, 1u << u);
            int npp = __builtin_popcount(n2);
            int b = __builtin_popcount(D.in[u] & ~n2);
            if (dp > best_dp) { best_dp = dp; u_dplus = u; }
            if (npp > best_npp) { best_npp = npp; u_npp = u; }
            if (b < best_B) { best_B = b; u_minB = u; }
            if (has_mcomp_at(D, u)) any_ok = true;
        }
        if (!has_mcomp_at(D, u_dplus)) fail_max_dplus++;
        if (!has_mcomp_at(D, u_npp)) fail_max_npp++;
        if (!has_mcomp_at(D, u_minB)) fail_min_B++;
        if (!any_ok) fail_any++;
    }
    cout << "Seed rules over " << n_trials << " random digraphs (n=6..12):" << endl;
    cout << "  fail_max_dplus=" << fail_max_dplus << " fail_max_npp=" << fail_max_npp
         << " fail_min_B=" << fail_min_B << " fail_any=" << fail_any << endl;

    // Part 2: MWU LP attack on M-Completion for alpha=2 digraphs (n=6..12)
    // Wait: for alpha=2, Q in M-Completion iff Q={u} (M(u)=empty, u king) OR Q={u,x} (x king of M(u), Q is QK)!
    for (int dig : {0, 1}) {
        for (int n : {7, 8, 9, 10, 12}) {
            double best_val = 1.0;
            int empty_cnt = 0;
            for (int restart = 0; restart < 120; restart++) {
                Digraph D(n);
                uint32_t nonadj[20] = {0};
                vector<pair<int,int>> pairs;
                for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
                shuffle(pairs.begin(), pairs.end(), rng);
                double np = 0.2 + 0.5 * (restart % 5) / 4.0;
                for (auto [i, j] : pairs) {
                    if (U(rng) < np && (nonadj[i] & nonadj[j]) == 0) {
                        nonadj[i] |= (1u << j); nonadj[j] |= (1u << i);
                    } else {
                        if (dig && rng() % 3 == 0) { D.add_arc(i, j); D.add_arc(j, i); }
                        else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                    }
                }
                auto eval_alpha2_mcomp = [&](const Digraph &G) -> double {
                    uint32_t full = (1u << G.n) - 1;
                    vector<uint32_t> covs;
                    for (int u = 0; u < G.n; u++) {
                        uint32_t Mu = full & ~((1u << u) | G.adj[u]);
                        if (Mu == 0) {
                            if (is_qk(G, 1u << u)) covs.push_back((1u << u) | G.out[u]);
                            continue;
                        }
                        for (uint32_t m = Mu; m; m &= m - 1) {
                            int x = __builtin_ctz(m);
                            // Check if x is a king of G[Mu]
                            uint32_t n1 = (1u << x) | (G.out[x] & Mu);
                            uint32_t n2 = n1;
                            for (uint32_t y = G.out[x] & Mu; y; y &= y - 1) n2 |= (G.out[__builtin_ctz(y)] & Mu);
                            if (n2 == Mu) {
                                uint32_t q = (1u << u) | (1u << x);
                                if (is_qk(G, q)) covs.push_back(nplus_closed(G, q));
                            }
                        }
                    }
                    if (covs.empty()) return 0.0;
                    vector<double> w(G.n, 1.0 / G.n), w_avg(G.n, 0.0);
                    int iters = 50; double eta = 0.6;
                    for (int it = 0; it < iters; it++) {
                        int bi = 0; double bv = -1;
                        for (int i = 0; i < (int)covs.size(); i++) {
                            double s = 0;
                            for (uint32_t x = covs[i]; x; x &= x - 1) s += w[__builtin_ctz(x)];
                            if (s > bv) { bv = s; bi = i; }
                        }
                        for (int v = 0; v < G.n; v++) w_avg[v] += w[v];
                        double sw = 0;
                        for (int v = 0; v < G.n; v++) {
                            if ((covs[bi] >> v) & 1) w[v] *= exp(-eta);
                            sw += w[v];
                        }
                        for (int v = 0; v < G.n; v++) w[v] /= sw;
                    }
                    double val = 0;
                    for (uint32_t c : covs) {
                        double s = 0;
                        for (uint32_t x = c; x; x &= x - 1) s += w_avg[__builtin_ctz(x)] / iters;
                        val = max(val, s);
                    }
                    return val;
                };
                auto is_a2 = [&](const Digraph &G) {
                    uint32_t full = (1u << G.n) - 1;
                    for (int i = 0; i < G.n; i++) {
                        uint32_t m = full & ~((1u << i) | G.adj[i]);
                        for (uint32_t x = m; x; x &= x - 1) {
                            int j = __builtin_ctz(x);
                            if ((m & ~(1u << j) & ~G.adj[j]) != 0) return false;
                        }
                    }
                    return true;
                };
                double cur = eval_alpha2_mcomp(D);
                if (cur == 0) empty_cnt++;
                best_val = min(best_val, cur);
                for (int step = 0; step < 300; step++) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int nst = rng() % (dig ? 4 : 3);
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                    D2.adj[u] &= ~(1u << v); D2.adj[v] &= ~(1u << u);
                    if (nst == 1) D2.add_arc(u, v);
                    else if (nst == 2) D2.add_arc(v, u);
                    else if (nst == 3) { D2.add_arc(u, v); D2.add_arc(v, u); }
                    if (nst == 0 && !is_a2(D2)) continue;
                    double val2 = eval_alpha2_mcomp(D2);
                    if (val2 == 0) empty_cnt++;
                    best_val = min(best_val, val2);
                    double T = max(0.003, 0.08 * (1.0 - step / 300.0));
                    if (val2 <= cur || U(rng) < exp((cur - val2) / T)) { D = D2; cur = val2; }
                }
            }
            cout << "alpha<=2 M-Comp LP SA dig=" << dig << " n=" << n
                 << ": min_WLQK=" << best_val << " empty=" << empty_cnt << endl;
        }
    }
    return 0;
}
