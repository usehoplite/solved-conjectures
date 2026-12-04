#include <bits/stdc++.h>
using namespace std;

// Search over oriented digraphs with alpha(D*) <= 2 and Delta(D_bar) <= 3
// checking Full Plain WLQK >= 1/2 over Q_aug = {{x} : x in S_ok} U {{u, m} : m in M(u), B(u) cap B(m) = empty}
// AND StrongSim (E[|Q cap N^-[v]|] + ... wait: we test Plain WLQK >= 1/2 first!)

struct Digraph {
    int n;
    vector<uint64_t> out;
    vector<uint64_t> non_adj; // symmetric, no self-loops
    Digraph(int n_) : n(n_), out(n_, 0), non_adj(n_, 0) {}
};

// Approximate LP value of max_{lambda in Delta(Q)} min_{v in V} Pr[v in N^+[Q]]
// using fictitious play / hedge (fast and accurate to ~0.002 in 400 iters)
double approx_lp_val(int n, const vector<uint64_t>& q_cov, int iters = 300) {
    int m = (int)q_cov.size();
    if (m == 0) return 0.0;
    vector<double> w(n, 1.0 / n);
    vector<double> lam_sum(m, 0.0);
    vector<double> v_cov_sum(n, 0.0);
    double eta = 0.25;
    double best_upper = 1.0;
    for (int t = 1; t <= iters; t++) {
        // find best Q for current w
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
            if (val > best_val) {
                best_val = val;
                best_q = q;
            }
        }
        if (best_val < best_upper) best_upper = best_val;
        lam_sum[best_q] += 1.0;
        // update w (multiplicative weights penalizing covered vertices)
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

struct T2Eval {
    bool valid;
    int n_T;
    int n_Sok;
    int n_Qaug;
    double lp_Sok;
    double lp_Qaug;
    double lp_Qaug_Tonly; // {x in S_ok} U {{u, m} : u in T, m in M_QK(u)}
};

T2Eval eval_t2(const Digraph& g) {
    int n = g.n;
    uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    // check Delta(D_bar) <= 3 and alpha <= 2
    for (int u = 0; u < n; u++) {
        if (__builtin_popcountll(g.non_adj[u]) > 3) return {false, 0, 0, 0, 1.0, 1.0, 1.0};
        uint64_t mu = g.non_adj[u];
        while (mu) {
            int v = __builtin_ctzll(mu);
            mu &= mu - 1;
            if (v > u && (g.non_adj[u] & g.non_adj[v])) return {false, 0, 0, 0, 1.0, 1.0, 1.0};
        }
    }
    vector<uint64_t> B(n, 0);
    vector<int> Sok, T;
    for (int u = 0; u < n; u++) {
        uint64_t r = (1ULL << u) | g.out[u];
        uint64_t tmp = g.out[u];
        while (tmp) {
            int w = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            r |= g.out[w];
        }
        B[u] = full & ~r;
        if (B[u] == 0) Sok.push_back(u);
        else T.push_back(u);
    }
    vector<uint64_t> q_sok, q_aug, q_aug_tonly;
    for (int x : Sok) {
        uint64_t cov = (1ULL << x) | g.out[x];
        q_sok.push_back(cov);
        q_aug.push_back(cov);
        q_aug_tonly.push_back(cov);
    }
    for (int u = 0; u < n; u++) {
        uint64_t mu = g.non_adj[u];
        while (mu) {
            int m = __builtin_ctzll(mu);
            mu &= mu - 1;
            if (m > u && (B[u] & B[m]) == 0) {
                uint64_t cov = (1ULL << u) | (1ULL << m) | g.out[u] | g.out[m];
                q_aug.push_back(cov);
                if (B[u] != 0 || B[m] != 0) q_aug_tonly.push_back(cov);
            }
        }
    }
    double v_sok = approx_lp_val(n, q_sok, 200);
    double v_tonly = approx_lp_val(n, q_aug_tonly, 200);
    double v_aug = approx_lp_val(n, q_aug, 200);
    return {true, (int)T.size(), (int)Sok.size(), (int)q_aug.size(), v_sok, v_aug, v_tonly};
}

Digraph random_valid_d3(int n, mt19937_64& rng) {
    Digraph g(n);
    // build random triangle-free graph with max degree <= 3 for non_adj
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if (__builtin_popcountll(g.non_adj[u]) < 3 && __builtin_popcountll(g.non_adj[v]) < 3 &&
            (g.non_adj[u] & g.non_adj[v]) == 0) {
            if (rng() % 100 < 85) {
                g.non_adj[u] |= (1ULL << v);
                g.non_adj[v] |= (1ULL << u);
            }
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
    mt19937_64 rng(42);
    for (int n : {12, 18, 24, 30}) {
        double min_sok = 1.0, min_tonly = 1.0, min_aug = 1.0;
        int trials = 200;
        int with_T = 0;
        for (int t = 0; t < trials; t++) {
            Digraph g = random_valid_d3(n, rng);
            // quick local search to minimize lp_Qaug_Tonly (by flipping arcs)
            T2Eval cur = eval_t2(g);
            for (int st = 0; st < 80; st++) {
                int u = rng() % n, v = rng() % n;
                if (u == v || ((g.non_adj[u] >> v) & 1ULL)) continue;
                bool uv = (g.out[u] >> v) & 1ULL;
                if (uv) { g.out[u] &= ~(1ULL << v); g.out[v] |= (1ULL << u); }
                else { g.out[v] &= ~(1ULL << u); g.out[u] |= (1ULL << v); }
                T2Eval nxt = eval_t2(g);
                if (nxt.lp_Qaug <= cur.lp_Qaug + 0.002) {
                    cur = nxt;
                } else {
                    if (uv) { g.out[v] &= ~(1ULL << u); g.out[u] |= (1ULL << v); }
                    else { g.out[u] &= ~(1ULL << v); g.out[v] |= (1ULL << u); }
                }
            }
            if (cur.n_T > 0) with_T++;
            min_sok = min(min_sok, cur.lp_Sok);
            min_tonly = min(min_tonly, cur.lp_Qaug_Tonly);
            min_aug = min(min_aug, cur.lp_Qaug);
        }
        cout << "n=" << n << " trials=" << trials << " with_T=" << with_T
             << " min_lp_Sok=" << fixed << setprecision(4) << min_sok
             << " min_lp_Tonly=" << min_tonly
             << " min_lp_Qaug=" << min_aug << "\n";
    }
    return 0;
}
