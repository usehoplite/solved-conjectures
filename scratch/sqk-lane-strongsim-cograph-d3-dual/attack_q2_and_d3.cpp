#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                uint32_t nxt = adj[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            return vis == ((1u << n) - 1u);
        };
        return bfs(out) && bfs(in);
    }
};

static uint32_t closed_out(const Digraph& D, uint32_t Q) {
    uint32_t c = Q, m = Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c |= D.out[u]; }
    return c;
}

static bool is_qk(const Digraph& D, uint32_t Q, uint32_t req_mask) {
    uint32_t c1 = closed_out(D, Q);
    uint32_t c2 = c1, m = c1 & ~Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c2 |= D.out[u]; }
    return (c2 & req_mask) == req_mask;
}

static vector<uint32_t> enumerate_qks(const Digraph& D, uint32_t allowed_mask, uint32_t req_mask, int limit = 6000) {
    int n = D.n;
    vector<uint32_t> confl(n, 0);
    for (int i = 0; i < n; ++i) confl[i] = D.out[i] | D.in[i] | (1u << i);
    vector<uint32_t> res;
    auto dfs = [&](auto&& self, uint32_t cur_q, uint32_t avail) -> void {
        if ((int)res.size() >= limit) return;
        if (avail == 0) {
            if (is_qk(D, cur_q, req_mask)) res.push_back(cur_q);
            return;
        }
        int v = __builtin_ctz(avail);
        uint32_t rest = avail & ~(1u << v);
        self(self, cur_q | (1u << v), rest & ~confl[v]);
        self(self, cur_q, rest);
    };
    dfs(dfs, 0u, allowed_mask);
    return res;
}

static Digraph gen_random_sc(int n, bool allow_digons, mt19937& rng) {
    for (int tries = 0; tries < 200; ++tries) {
        Digraph D(n);
        int p_pct = 20 + (rng() % 55);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((int)(rng() % 100) < p_pct) {
                    int r = rng() % (allow_digons ? 5 : 2);
                    if (r == 0 || r == 2) D.add_arc(u, v);
                    else if (r == 1 || r == 3) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
        if (D.is_strongly_connected()) return D;
    }
    return Digraph(0);
}

// Adversarial test of (Q*, Q2_maxw) and (Q*, best_disj_Q2):
// Given a digraph D and its QKs, search for (w, c) >= 0 (specifically c supported on Q*,
// since that's the ONLY case where Psi(Q*) can be negative!) that makes BOTH Psi(Q*) < 0
// AND Psi(Q2) < 0!
// WAIT A SECOND! Think about that!
// If c is supported on Q*, then c(Q*) = c(V), so c(V) - 2c(Q*) = -C.
// And for ANY Q2 disjoint from Q*, c(Q2) = 0, so c(V) - 2c(Q2) = +C!
// Then max(Psi(Q*), Psi(Q2)) >= 0 for ALL C >= 0 IFF:
//   (2 w(N^+[Q*]) - W) + (2 w(N^+[Q2]) - W) >= 0  <=>  w(N^+[Q*]) + w(N^+[Q2]) >= W !!
// OH!! MY!! GOD!!
// Look how clean that equivalence is:
// For fixed w >= 0 and Q* maximizing w(N^+[Q]),
// there exists c >= 0 making max(Psi(Q*), Psi(Q2)) < 0 (for a disjoint Q2)
// IF AND ONLY IF  w(N^+[Q*]) + w(N^+[Q2]) < w(V) !!
// Let's test BOTH:
//   (A) Does w(N^+[Q*]) + w(N^+[Q2_maxw]) >= w(V) ALWAYS hold (for all w >= 0)?!
//   (B) Even if Q2 is NOT disjoint from Q*, does there ALWAYS exist Q2 with Psi(Q*) + Psi(Q2) >= 0?
//   (C) On general SC digraphs, what is min_{w >= 0} (w(N^+[Q*]) + max_{Q2 cap Q* = 0} w(N^+[Q2])) / w(V)?!
int main() {
    mt19937 rng(1234567);

    cout << "=== ADVERSARIAL ATTACK ON (Q*, Q2_disj): Testing w(N^+[Q*]) + max_{Q2 disj Q*} w(N^+[Q2]) >= w(V) ===\n";
    int total_sc = 0, has_no_disj = 0, sum_fail_rand = 0, sum_fail_adv = 0;
    double min_ratio = 10.0;
    Digraph best_ce_D;
    vector<int> best_ce_w;
    uint32_t best_ce_qs = 0, best_ce_q2 = 0;

    for (int n = 4; n <= 9; ++n) {
        int trials = (n <= 7) ? 1000 : 500;
        for (int t = 0; t < trials; ++t) {
            Digraph D = gen_random_sc(n, t % 3 == 0, rng);
            if (D.n == 0) continue;
            uint32_t full = (1u << n) - 1u;
            auto qks = enumerate_qks(D, full, full, 4000);
            if (qks.empty() || (int)qks.size() >= 4000) continue;
            int m = (int)qks.size();
            vector<uint32_t> cov(m);
            for (int i = 0; i < m; ++i) cov[i] = closed_out(D, qks[i]);
            total_sc++;

            // Test 30 adversarial weight vectors w (including sparse 0/1 weights and vertex-concentrated weights!)
            for (int wt = 0; wt < 30; ++wt) {
                vector<int> w(n, 0);
                int W = 0;
                if (wt < 10) {
                    // Sparse 0/1 weights
                    for (int v = 0; v < n; ++v) { w[v] = (rng() % 3 == 0) ? 1 : 0; W += w[v]; }
                } else if (wt < 20) {
                    // Small integer weights 0..5
                    for (int v = 0; v < n; ++v) { w[v] = rng() % 6; W += w[v]; }
                } else {
                    // Concentrated on 2 or 3 vertices
                    int k = 2 + (rng() % 2);
                    for (int j = 0; j < k; ++j) { int v = rng() % n; w[v] += 1 + (rng() % 3); }
                    W = accumulate(w.begin(), w.end(), 0);
                }
                if (W == 0) continue;

                // Find ALL Q* maximizing w(N^+[Q]); pick the WORST tie-break (or best tie-break!)
                int best_w1 = -1;
                for (int i = 0; i < m; ++i) {
                    int s = 0;
                    for (int v = 0; v < n; ++v) if ((cov[i] >> v) & 1u) s += w[v];
                    best_w1 = max(best_w1, s);
                }
                // Check BEST tie-break among Q* maximizing w(N^+[Q])
                int best_pair_sum = -1;
                bool any_disj_for_opt = false;
                uint32_t chosen_qs = 0, chosen_q2 = 0;
                for (int i = 0; i < m; ++i) {
                    int s1 = 0;
                    for (int v = 0; v < n; ++v) if ((cov[i] >> v) & 1u) s1 += w[v];
                    if (s1 != best_w1) continue;
                    int best_w2 = -1;
                    uint32_t bq2 = 0;
                    for (int j = 0; j < m; ++j) {
                        if ((qks[i] & qks[j]) == 0) {
                            int s2 = 0;
                            for (int v = 0; v < n; ++v) if ((cov[j] >> v) & 1u) s2 += w[v];
                            if (s2 > best_w2) { best_w2 = s2; bq2 = qks[j]; }
                        }
                    }
                    if (best_w2 >= 0) {
                        any_disj_for_opt = true;
                        if (s1 + best_w2 > best_pair_sum) {
                            best_pair_sum = s1 + best_w2;
                            chosen_qs = qks[i];
                            chosen_q2 = bq2;
                        }
                    }
                }
                if (!any_disj_for_opt) {
                    has_no_disj++;
                    continue;
                }
                double ratio = (double)best_pair_sum / (double)W;
                if (ratio < min_ratio) {
                    min_ratio = ratio;
                    best_ce_D = D;
                    best_ce_w = w;
                    best_ce_qs = chosen_qs;
                    best_ce_q2 = chosen_q2;
                }
                if (best_pair_sum < W) {
                    sum_fail_adv++;
                }
            }
        }
    }
    cout << "Tested SC digraphs: " << total_sc << " (x30 weights = " << total_sc * 30 << " pairs)\n"
         << "  No disjoint Q2 for ANY max-w Q*: " << has_no_disj << "\n"
         << "  w(N^+[Q*]) + max_{Q2 disj Q*} w(N^+[Q2]) < w(V) fails: " << sum_fail_adv
         << " | min ratio = " << fixed << setprecision(6) << min_ratio << "\n";
    if (min_ratio < 1.0 - 1e-9) {
        cout << "  FOUND COUNTEREXAMPLE to (Q*, Q2_disj) sum >= W! n=" << best_ce_D.n << "\n  w = [";
        for (int v = 0; v < best_ce_D.n; ++v) cout << best_ce_w[v] << (v + 1 < best_ce_D.n ? "," : "]\n");
        cout << "  Arcs: ";
        for (int u = 0; u < best_ce_D.n; ++u)
            for (int v = 0; v < best_ce_D.n; ++v) if (best_ce_D.has_arc(u, v)) cout << u << "->" << v << " ";
        cout << "\n  Q*={";
        for (int v = 0; v < best_ce_D.n; ++v) if ((best_ce_qs >> v) & 1u) cout << v << ",";
        cout << "} Q2={";
        for (int v = 0; v < best_ce_D.n; ++v) if ((best_ce_q2 >> v) & 1u) cout << v << ",";
        cout << "}\n";
    }

    // Also test on P7 (the Paley 7-tournament, which is semicomplete, 3-acyclic, Delta^- = Delta^+ = 3):
    // Wait: on P7, Lane 119 ALREADY proved w(N^+[k*]) + w(N^+[k2]) >= w(V) for ALL w >= 0!
    // What about on ALL SC cographs? Let's test if w(N^+[Q*]) + max_{Q2 disj Q*} w(N^+[Q2]) >= w(V) fails on SC cographs!
    cout << "\n=== ADVERSARIAL ATTACK ON (Q*, Q2_disj) FOR SC COGRAPHS (n=4..10) ===\n";
    int cog_tot = 0, cog_nodisj = 0, cog_fail = 0;
    double cog_min_r = 10.0;
    auto gen_cograph_rec = [&](auto&& self, int l, int r, vector<uint32_t>& adj) -> void {
        int sz = r - l;
        if (sz <= 1) return;
        int split = l + 1 + (int)(rng() % (sz - 1));
        if (rng() & 1u) {
            for (int u = l; u < split; ++u)
                for (int v = split; v < r; ++v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
        }
        self(self, l, split, adj);
        self(self, split, r, adj);
    };
    for (int n = 4; n <= 10; ++n) {
        for (int t = 0; t < 300; ++t) {
            Digraph D(0);
            for (int tries = 0; tries < 100; ++tries) {
                vector<uint32_t> adj(n, 0);
                int split = 1 + (int)(rng() % (n - 1));
                for (int u = 0; u < split; ++u)
                    for (int v = split; v < n; ++v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                gen_cograph_rec(gen_cograph_rec, 0, split, adj);
                gen_cograph_rec(gen_cograph_rec, split, n, adj);
                Digraph cand(n);
                bool dig = (t % 2 == 1);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if ((adj[u] >> v) & 1u) {
                            int r = rng() % (dig ? 5 : 2);
                            if (r == 0 || r == 2) cand.add_arc(u, v);
                            else if (r == 1 || r == 3) cand.add_arc(v, u);
                            else { cand.add_arc(u, v); cand.add_arc(v, u); }
                        }
                if (cand.is_strongly_connected()) { D = cand; break; }
            }
            if (D.n == 0) continue;
            uint32_t full = (1u << n) - 1u;
            auto qks = enumerate_qks(D, full, full, 4000);
            if (qks.empty() || (int)qks.size() >= 4000) continue;
            int m = (int)qks.size();
            vector<uint32_t> cov(m);
            for (int i = 0; i < m; ++i) cov[i] = closed_out(D, qks[i]);
            cog_tot++;
            for (int wt = 0; wt < 30; ++wt) {
                vector<int> w(n, 0);
                int W = 0;
                for (int v = 0; v < n; ++v) { w[v] = (rng() % 4 == 0) ? (1 + (rng() % 4)) : 0; W += w[v]; }
                if (W == 0) continue;
                int best_w1 = -1;
                for (int i = 0; i < m; ++i) {
                    int s = 0; for (int v = 0; v < n; ++v) if ((cov[i] >> v) & 1u) s += w[v];
                    best_w1 = max(best_w1, s);
                }
                int best_pair = -1; bool has_d = false;
                for (int i = 0; i < m; ++i) {
                    int s1 = 0; for (int v = 0; v < n; ++v) if ((cov[i] >> v) & 1u) s1 += w[v];
                    if (s1 != best_w1) continue;
                    for (int j = 0; j < m; ++j) {
                        if ((qks[i] & qks[j]) == 0) {
                            has_d = true;
                            int s2 = 0; for (int v = 0; v < n; ++v) if ((cov[j] >> v) & 1u) s2 += w[v];
                            best_pair = max(best_pair, s1 + s2);
                        }
                    }
                }
                if (!has_d) { cog_nodisj++; continue; }
                double r = (double)best_pair / W;
                cog_min_r = min(cog_min_r, r);
                if (best_pair < W) cog_fail++;
            }
        }
    }
    cout << "Tested SC cographs: " << cog_tot << " (x30 weights = " << cog_tot * 30 << " pairs)\n"
         << "  No disjoint Q2: " << cog_nodisj << " | sum < W fails: " << cog_fail
         << " | min ratio = " << cog_min_r << "\n";
    return 0;
}
