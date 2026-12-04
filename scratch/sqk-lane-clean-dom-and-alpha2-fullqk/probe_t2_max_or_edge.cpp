#include <bits/stdc++.h>
using namespace std;

// Test: On ANY digraph D with alpha(D) <= 2 (both Delta(D_bar)<=3 and unbounded),
// and ANY weights w >= 0:
//   Let M1 = max_{v in V} w(N^+[v]) / W
//   Let E_avg = (sum_{{x,y} in E(D_bar)} w_x w_y w(N^+[{x,y}])) / (W * sum_{{x,y} in E(D_bar)} w_x w_y)
//   Let M2 = max_{{x,y} in E(D_bar)} w(N^+[{x,y}]) / W
// Can we EVER have BOTH M1 < 0.5 AND E_avg < 0.5?
// Can we EVER have BOTH M1 < 0.5 AND M2 < 0.5?

struct Digraph {
    int n;
    vector<uint64_t> out;
    vector<uint64_t> non_adj;
    Digraph(int n_) : n(n_), out(n_, 0), non_adj(n_, 0) {}
};

pair<double, pair<double, double>> eval_w(const Digraph& g, const vector<double>& w) {
    int n = g.n;
    double W = 0;
    for (double x : w) W += x;
    if (W <= 0) return {1.0, {1.0, 1.0}};
    double m1 = 0.0;
    for (int v = 0; v < n; v++) {
        uint64_t mask = (1ULL << v) | g.out[v];
        double cov = 0.0;
        while (mask) { int u = __builtin_ctzll(mask); mask &= mask - 1; cov += w[u]; }
        m1 = max(m1, cov / W);
    }
    double esum = 0.0, ecov = 0.0, m2 = 0.0;
    for (int x = 0; x < n; x++) {
        uint64_t mx = g.non_adj[x];
        while (mx) {
            int y = __builtin_ctzll(mx);
            mx &= mx - 1;
            if (y <= x) continue;
            double wt = w[x] * w[y];
            uint64_t mask = (1ULL << x) | (1ULL << y) | g.out[x] | g.out[y];
            double cov = 0.0;
            while (mask) { int u = __builtin_ctzll(mask); mask &= mask - 1; cov += w[u]; }
            m2 = max(m2, cov / W);
            esum += wt;
            ecov += wt * (cov / W);
        }
    }
    double eavg = (esum > 1e-15) ? (ecov / esum) : 1.0;
    return {m1, {eavg, m2}};
}

Digraph random_graph(int n, int max_deg, mt19937_64& rng) {
    Digraph g(n);
    vector<pair<int,int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    shuffle(pairs.begin(), pairs.end(), rng);
    for (auto [u, v] : pairs) {
        if ((max_deg == 0 || (__builtin_popcountll(g.non_adj[u]) < max_deg && __builtin_popcountll(g.non_adj[v]) < max_deg))
            && (g.non_adj[u] & g.non_adj[v]) == 0) {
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

void run_test(int n, int max_deg, int trials, const string& label) {
    mt19937_64 rng(12345 + n * 100 + max_deg);
    double best_max_m1_eavg = 1.0;
    double best_max_m1_m2 = 1.0;
    int fails_eavg = 0, fails_m2 = 0;
    for (int t = 0; t < trials; t++) {
        Digraph g = random_graph(n, max_deg, rng);
        vector<double> w(n, 1.0);
        // optimize w and arcs to minimize max(M1, E_avg)
        auto cur = eval_w(g, w);
        double cur_obj = max(cur.first, cur.second.first);
        for (int st = 0; st < 400; st++) {
            if (st % 2 == 0) {
                // perturb w
                int i = rng() % n;
                double old = w[i];
                double delta = uniform_real_distribution<double>(-0.5, 0.5)(rng);
                w[i] = max(0.0, w[i] + delta);
                auto nxt = eval_w(g, w);
                double nxt_obj = max(nxt.first, nxt.second.first);
                if (nxt_obj <= cur_obj) { cur = nxt; cur_obj = nxt_obj; }
                else w[i] = old;
            } else {
                // flip an arc
                int u = rng() % n, v = rng() % n;
                if (u == v || ((g.non_adj[u] >> v) & 1ULL)) continue;
                bool uv = (g.out[u] >> v) & 1ULL;
                if (uv) { g.out[u] &= ~(1ULL << v); g.out[v] |= (1ULL << u); }
                else { g.out[v] &= ~(1ULL << u); g.out[u] |= (1ULL << v); }
                auto nxt = eval_w(g, w);
                double nxt_obj = max(nxt.first, nxt.second.first);
                if (nxt_obj <= cur_obj) { cur = nxt; cur_obj = nxt_obj; }
                else {
                    if (uv) { g.out[v] &= ~(1ULL << u); g.out[u] |= (1ULL << v); }
                    else { g.out[u] &= ~(1ULL << v); g.out[v] |= (1ULL << u); }
                }
            }
        }
        best_max_m1_eavg = min(best_max_m1_eavg, max(cur.first, cur.second.first));
        best_max_m1_m2 = min(best_max_m1_m2, max(cur.first, cur.second.second));
        if (max(cur.first, cur.second.first) < 0.5 - 1e-6) fails_eavg++;
        if (max(cur.first, cur.second.second) < 0.5 - 1e-6) fails_m2++;
    }
    cout << label << " n=" << n << ": min max(M1,E_avg)=" << fixed << setprecision(5) << best_max_m1_eavg
         << " (fails=" << fails_eavg << ")  min max(M1,M2)=" << best_max_m1_m2
         << " (fails=" << fails_m2 << ")\n";
}

int main() {
    for (int n : {6, 8, 10, 14, 20}) run_test(n, 3, 200, "Delta<=3 ");
    for (int n : {6, 8, 10, 14, 20}) run_test(n, 0, 200, "Unbounded");
    return 0;
}
