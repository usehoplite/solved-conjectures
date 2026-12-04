#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[16], in[16], adj[16];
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

// Prune Q (valid QK of D) maximally with respect to Q0 (remove any v in Q cap Q0 that is redundant)
uint32_t prune_for_Q0(const Digraph &D, uint32_t Q, uint32_t Q0) {
    uint32_t full = (1u << D.n) - 1;
    uint32_t cur = Q;
    // Greedy removal of Q cap Q0 vertices that are still 2-dominated by cur \ {v}
    bool changed = true;
    while (changed) {
        changed = false;
        for (uint32_t x = cur & Q0; x; x &= x - 1) {
            int v = __builtin_ctz(x);
            uint32_t cand = cur & ~(1u << v);
            if (cand && npp_closed(D, cand) == full) {
                cur = cand;
                changed = true;
                break;
            }
        }
    }
    return cur;
}

// Compute D-pruned M-Completion QKs intersected with Q0, and run MWU LP for max_w min_{Q} w(Q cap Q0)
double eval_dpruned_mcomp_fsqk(const Digraph &D, uint32_t Q0) {
    uint32_t full = (1u << D.n) - 1;
    vector<uint32_t> q0_hits;
    unordered_set<uint32_t> seen;
    for (int u = 0; u < D.n && (int)q0_hits.size() < 250; u++) {
        uint32_t n2_u = npp_closed(D, 1u << u);
        uint32_t Bu = D.in[u] & ~n2_u;
        uint32_t Mu = full & ~((1u << u) | D.adj[u]);
        if (Mu == 0) {
            if (Bu == 0) {
                uint32_t qp = prune_for_Q0(D, 1u << u, Q0) & Q0;
                if (seen.insert(qp).second) q0_hits.push_back(qp);
            }
            continue;
        }
        int local_cnt = 0;
        function<void(uint32_t, uint32_t, uint32_t)> rec = [&](uint32_t cand, uint32_t cur_q, uint32_t cur_npp) {
            if ((int)q0_hits.size() >= 250 || local_cnt >= 100) return;
            if (cur_npp == Mu) {
                local_cnt++;
                if ((Bu & ~npp_closed(D, cur_q)) == 0) {
                    uint32_t Q = cur_q | (1u << u);
                    uint32_t qp = prune_for_Q0(D, Q, Q0) & Q0;
                    if (seen.insert(qp).second) q0_hits.push_back(qp);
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
                next_cand &= ~(1u << w);
            }
        };
        rec(Mu, 0, 0);
    }
    if (q0_hits.empty()) return 1.0;
    // MWU for max_{w in Delta(Q0)} min_{h in q0_hits} w(h)
    vector<int> q0_verts;
    for (int i = 0; i < D.n; i++) if ((Q0 >> i) & 1) q0_verts.push_back(i);
    int k = q0_verts.size();
    vector<double> w(D.n, 0.0), w_avg(D.n, 0.0);
    for (int v : q0_verts) w[v] = 1.0 / k;
    int iters = 60; double eta = 0.6;
    for (int it = 0; it < iters; it++) {
        int bi = 0; double bv = 2.0;
        for (int i = 0; i < (int)q0_hits.size(); i++) {
            double s = 0;
            for (uint32_t x = q0_hits[i]; x; x &= x - 1) s += w[__builtin_ctz(x)];
            if (s < bv) { bv = s; bi = i; }
        }
        for (int v : q0_verts) w_avg[v] += w[v];
        // Increase weight on vertices in q0_hits[bi] (maximizer wants min_h w(h) large!)
        double sw = 0;
        for (int v : q0_verts) {
            if ((q0_hits[bi] >> v) & 1) w[v] *= exp(eta);
            sw += w[v];
        }
        for (int v : q0_verts) w[v] /= sw;
    }
    double val = 2.0;
    for (uint32_t h : q0_hits) {
        double s = 0;
        for (uint32_t x = h; x; x &= x - 1) s += w_avg[__builtin_ctz(x)] / iters;
        val = min(val, s);
    }
    return val;
}

int main() {
    mt19937 rng(98765);
    uniform_real_distribution<double> U(0, 1);
    for (int dig : {0, 1}) {
        for (int n : {6, 7, 8, 9, 10}) {
            double max_val = 0.0;
            Digraph best_D(n);
            uint32_t best_Q0 = 0;
            for (int restart = 0; restart < 120; restart++) {
                Digraph D(n);
                int k = 2 + (restart % max(1, n - 3));
                uint32_t Q0 = (1u << k) - 1; // 0..k-1 is IS Q0, k..n-1 is U
                // Make sure every vertex in Q0 has an in-neighbor in U, and U is source-free!
                for (int i = 0; i < k; i++) D.add_arc(k + (rng() % (n - k)), i);
                for (int i = k; i < n; i++) D.add_arc(k + ((i - k + 1) % (n - k)), i);
                double p = 0.25 + 0.45 * (restart % 4) / 3.0;
                for (int i = 0; i < n; i++)
                    for (int j = i + 1; j < n; j++) {
                        if (i < k && j < k) continue; // Q0 is IS
                        if ((D.adj[i] >> j) & 1) continue;
                        if (dig) {
                            if (U(rng) < p) D.add_arc(i, j);
                            if (U(rng) < p) D.add_arc(j, i);
                        } else if (U(rng) < p) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                double cur = eval_dpruned_mcomp_fsqk(D, Q0);
                if (cur > max_val) { max_val = cur; best_D = D; best_Q0 = Q0; }
                for (int step = 0; step < 300; step++) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v || (u < k && v < k)) continue;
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
                    double val2 = eval_dpruned_mcomp_fsqk(D2, Q0);
                    if (val2 > max_val) { max_val = val2; best_D = D2; best_Q0 = Q0; }
                    double T = max(0.003, 0.08 * (1.0 - step / 300.0));
                    if (val2 >= cur || U(rng) < exp((val2 - cur) / T)) { D = D2; cur = val2; }
                }
            }
            cout << "D-pruned M-Comp FSQK SA dig=" << dig << " n=" << n
                 << ": max_val=" << max_val << endl;
            if (max_val > 0.505) {
                cout << "  POSSIBLE CE! dig=" << dig << " n=" << n << " Q0=" << best_Q0 << endl;
                for (int i = 0; i < n; i++) {
                    cout << "    " << i << ":";
                    for (int j = 0; j < n; j++) if ((best_D.out[i] >> j) & 1) cout << " " << j;
                    cout << endl;
                }
            }
        }
    }
    return 0;
}
