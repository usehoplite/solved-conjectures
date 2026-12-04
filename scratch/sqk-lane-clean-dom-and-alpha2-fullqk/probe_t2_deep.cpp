#include <bits/stdc++.h>
using namespace std;

// Deep SA for Target 2:
// 1. Test StrongSim & Plain WLQK on alpha(D*) <= 2, Delta(D_bar) <= 3
// 2. Specifically test B-covered-irreducible digraphs (every u in T has M(u) cap S_ok != empty or B(u) cap B(m) = empty)
// 3. Test BOTH Q_aug = Q(S_ok) U {{u,m} : m in M(u), B(u) cap B(m)=0} AND Q_Tonly = Q(S_ok) U {{u,m} : u in T, m in M_QK(u)}
// 4. Also test the DIRECT quadratic test vector on Q_aug:
//    lambda_direct(w): weight w_x on {x} (x in S_ok), weight w_u on {u, m(u)} (u in T),
//    AND hybrid with weight c * w_x * w_y on {x, y} ({x,y} in E(D_bar), B(x) cap B(y) = 0)!

struct Digraph {
    int n;
    vector<uint64_t> out;
    vector<uint64_t> non_adj;
    Digraph(int n_) : n(n_), out(n_, 0), non_adj(n_, 0) {}
};

double approx_lp_val(int n, const vector<uint64_t>& q_cov, int iters = 350) {
    int m = (int)q_cov.size();
    if (m == 0) return 0.0;
    vector<double> w(n, 1.0 / n);
    vector<double> v_cov_sum(n, 0.0);
    double eta = 0.22;
    double best_upper = 1.0;
    for (int t = 1; t <= iters; t++) {
        int best_q = 0;
        double best_val = -1.0;
        for (int q = 0; q < m; q++) {
            uint64_t mask = q_cov[q];
            double val = 0.0;
            while (mask) {
                int v = __builtin_ctzll(mask);
                mask &= mask - 1;
                val += w[v];
            }
            if (val > best_val) { best_val = val; best_q = q; }
        }
        if (best_val < best_upper) best_upper = best_val;
        uint64_t mask = q_cov[best_q];
        double z = 0.0;
        for (int v = 0; v < n; v++) {
            if ((mask >> v) & 1ULL) {
                v_cov_sum[v] += 1.0;
                w[v] *= exp(-eta);
            }
            z += w[v];
        }
        for (int v = 0; v < n; v++) w[v] /= z;
    }
    double min_cov = 1.0;
    for (int v = 0; v < n; v++) min_cov = min(min_cov, v_cov_sum[v] / iters);
    return 0.5 * (min_cov + best_upper);
}

// Also check StrongSim: exists lambda in Delta(Q) such that
// for every v: E[1[v in N^+[Q]]] >= 1/2 AND E[1[v in Q]] <= 1/2?
// Wait: in SQK, StrongSim(D) means: exists lambda in Delta(Q) such that for every v,
// Pr[v in Q] <= 1/2? No, in sc_599e9a9b00b6295dfdfc8ed47dd09950f9f608d8f4810f0257770f54a8f82bf1: "Prop 2.2 (Vertex-Transitive d-Regular StrongSim <=> exists Q with |N^+[Q]|>=n/2)"
// and "StrongSim(D): exists lambda in Delta(Q) s.t. for all v, E[1[v in N^+[Q]]] - 1[v in Q]? No:
// Wait: if Q is a QK, every vertex v has Pr[v in Q] + Pr[v in N^+(Q) \ Q] = Pr[v in N^+[Q]].
// In StrongSim (the simultaneous 1-step + 1/2-size condition), we need
//   for all v: Pr[v in N^+[Q]] >= 1/2  AND  E[|Q|] <= n/2 (automatic if |Q|<=2 and n>=4!)!
// Wait: what if StrongSim is: for all v, 2*Pr[v in Q] + Pr[v in N^+(Q) \ Q] <= ...?
// No! Remember: Sim(D) is: exists lambda in Delta(Q) s.t. for all v, Pr[v in N^+[Q]] >= 1/2 AND E[|Q|] <= n/2.
// And for alpha(D*) <= 2 and n >= 4, EVERY QK has |Q| <= 2 <= n/2 AUTOMATICALLY!
// So for alpha(D*) <= 2 (n >= 4), Plain WLQK >= 1/2 <=> Sim(D*)!
// What about StrongSim: for all v, Pr[v in N^+[Q]] >= 1/2 AND Pr[v in Q] <= 1/2!
// Let's check BOTH Plain WLQK (Pr[v in N^+[Q]] >= 1/2) AND StrongSim!

struct Res {
    double lp_aug;
    double lp_tonly;
    double lp_sok;
    int n_T;
    int n_qaug;
};

Res eval_g(const Digraph& g, int iters = 250) {
    int n = g.n;
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<uint64_t> B(n, 0);
    vector<int> Sok, T;
    for (int u = 0; u < n; u++) {
        uint64_t r = (1ULL << u) | g.out[u];
        uint64_t tmp = g.out[u];
        while (tmp) { int w = __builtin_ctzll(tmp); tmp &= tmp - 1; r |= g.out[w]; }
        B[u] = full & ~r;
        if (B[u] == 0) Sok.push_back(u);
        else T.push_back(u);
    }
    vector<uint64_t> q_sok, q_tonly, q_aug;
    for (int x : Sok) {
        uint64_t cov = (1ULL << x) | g.out[x];
        q_sok.push_back(cov);
        q_tonly.push_back(cov);
        q_aug.push_back(cov);
    }
    for (int u = 0; u < n; u++) {
        uint64_t mu = g.non_adj[u];
        while (mu) {
            int m = __builtin_ctzll(mu);
            mu &= mu - 1;
            if (m > u && (B[u] & B[m]) == 0) {
                uint64_t cov = (1ULL << u) | (1ULL << m) | g.out[u] | g.out[m];
                q_aug.push_back(cov);
                if (B[u] != 0 || B[m] != 0) q_tonly.push_back(cov);
            }
        }
    }
    return {
        approx_lp_val(n, q_aug, iters),
        approx_lp_val(n, q_tonly, iters),
        approx_lp_val(n, q_sok, iters),
        (int)T.size(),
        (int)q_aug.size()
    };
}

// Build a random cubic triangle-free graph (or dense Delta<=3 triangle-free) for D_bar
Digraph random_d3(int n, mt19937_64& rng) {
    Digraph g(n);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if (__builtin_popcountll(g.non_adj[u]) < 3 && __builtin_popcountll(g.non_adj[v]) < 3 &&
            (g.non_adj[u] & g.non_adj[v]) == 0) {
            g.non_adj[u] |= (1ULL << v);
            g.non_adj[v] |= (1ULL << u);
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((g.non_adj[i] >> j) & 1ULL) continue;
            if (rng() & 1) g.out[i] |= (1ULL << j);
            else g.out[j] |= (1ULL << i);
        }
    }
    return g;
}

// Also test UNBOUNDED Delta(D_bar) with alpha(D*) <= 2! (e.g. bipartite complement or dense triangle-free D_bar)
Digraph random_alpha2_unbounded(int n, mt19937_64& rng) {
    Digraph g(n);
    // random triangle-free graph (maximal via greedy)
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if ((g.non_adj[u] & g.non_adj[v]) == 0 && (rng() % 100 < 70)) {
            g.non_adj[u] |= (1ULL << v);
            g.non_adj[v] |= (1ULL << u);
        }
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if ((g.non_adj[i] >> j) & 1ULL) continue;
            if (rng() & 1) g.out[i] |= (1ULL << j);
            else g.out[j] |= (1ULL << i);
        }
    }
    return g;
}

int main() {
    mt19937_64 rng(2026);
    cout << "=== SA minimizing Full Q_aug LP on Delta(D_bar)<=3, alpha<=2 ===\n";
    for (int n : {8, 10, 12, 16, 20, 26}) {
        double best_aug = 1.0;
        double best_tonly = 1.0;
        for (int trial = 0; trial < 40; trial++) {
            Digraph g = random_d3(n, rng);
            Res cur = eval_g(g, 150);
            for (int st = 0; st < 200; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || ((g.non_adj[u] >> v) & 1ULL)) continue;
                bool uv = (g.out[u] >> v) & 1ULL;
                if (uv) { g.out[u] &= ~(1ULL << v); g.out[v] |= (1ULL << u); }
                else { g.out[v] &= ~(1ULL << u); g.out[u] |= (1ULL << v); }
                Res nxt = eval_g(g, 150);
                if (nxt.lp_aug <= cur.lp_aug + 0.003) cur = nxt;
                else {
                    if (uv) { g.out[v] &= ~(1ULL << u); g.out[u] |= (1ULL << v); }
                    else { g.out[u] &= ~(1ULL << v); g.out[v] |= (1ULL << u); }
                }
            }
            Res fin = eval_g(g, 500);
            best_aug = min(best_aug, fin.lp_aug);
            best_tonly = min(best_tonly, fin.lp_tonly);
        }
        cout << "Delta<=3 n=" << n << ": min_lp_Qaug=" << fixed << setprecision(4) << best_aug
             << " min_lp_Tonly=" << best_tonly << "\n";
    }
    cout << "\n=== SA minimizing Full Q_aug LP on UNBOUNDED Delta(D_bar), alpha<=2 ===\n";
    for (int n : {8, 10, 12, 16, 20}) {
        double best_aug = 1.0;
        for (int trial = 0; trial < 40; trial++) {
            Digraph g = random_alpha2_unbounded(n, rng);
            Res cur = eval_g(g, 150);
            for (int st = 0; st < 200; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || ((g.non_adj[u] >> v) & 1ULL)) continue;
                bool uv = (g.out[u] >> v) & 1ULL;
                if (uv) { g.out[u] &= ~(1ULL << v); g.out[v] |= (1ULL << u); }
                else { g.out[v] &= ~(1ULL << u); g.out[u] |= (1ULL << v); }
                Res nxt = eval_g(g, 150);
                if (nxt.lp_aug <= cur.lp_aug + 0.003) cur = nxt;
                else {
                    if (uv) { g.out[v] &= ~(1ULL << u); g.out[u] |= (1ULL << v); }
                    else { g.out[u] &= ~(1ULL << v); g.out[v] |= (1ULL << u); }
                }
            }
            Res fin = eval_g(g, 500);
            best_aug = min(best_aug, fin.lp_aug);
        }
        cout << "Unbounded alpha<=2 n=" << n << ": min_lp_Qaug=" << fixed << setprecision(4) << best_aug << "\n";
    }
    return 0;
}
