#include <bits/stdc++.h>
using namespace std;

// Fast exact-ish simplex / Frank-Wolfe / MWU minimax LP solver for Plain WLQK on alpha<=2 digraphs
// Given m QKs (cov[0..m-1] bitmasks of N^+[Q]) on n vertices:
// Find min_{w in Delta(V)} max_{i} w(cov[i]) via fast dual/primal MWU + exact check.
// Actually for n <= 14, we can run 400 steps of Hedge / MWU (takes microseconds) to get a tight upper bound on val_WLQK!
static double approx_wlqk(int n, const vector<uint32_t>& covs, vector<double>& best_w) {
    int m = (int)covs.size();
    if (m == 0) return 0.0;
    vector<double> w(n, 1.0 / n);
    best_w = w;
    double best_val = 1.0;
    // MWU minimizing max_i <cov_i, w>
    for (int iter = 0; iter < 250; iter++) {
        // Find worst QK i* maximizing <cov_i, w>
        int best_i = 0;
        double mx = -1.0;
        for (int i = 0; i < m; i++) {
            double s = 0.0;
            uint32_t mask = covs[i];
            while (mask) {
                int v = __builtin_ctz(mask);
                s += w[v];
                mask &= mask - 1;
            }
            if (s > mx) { mx = s; best_i = i; }
        }
        if (mx < best_val) {
            best_val = mx;
            best_w = w;
        }
        // Multiplicative weights update: downweight vertices in covs[best_i]
        double eta = 0.4 / sqrt(1.0 + iter * 0.05);
        double sum = 0.0;
        uint32_t mask = covs[best_i];
        for (int v = 0; v < n; v++) {
            if ((mask >> v) & 1) w[v] *= exp(-eta);
            sum += w[v];
        }
        for (int v = 0; v < n; v++) w[v] /= sum;
    }
    return best_val;
}

static bool is_alpha_le_2(int n, const vector<uint32_t>& adj) {
    // Non-edge adjacency
    uint32_t non[20] = {0};
    uint32_t all = (1u << n) - 1;
    for (int i = 0; i < n; i++) {
        uint32_t in_i = 0;
        for (int j = 0; j < n; j++) if ((adj[j] >> i) & 1) in_i |= (1u << j);
        non[i] = all & ~((1u << i) | adj[i] | in_i);
    }
    for (int i = 0; i < n; i++) {
        uint32_t ni = non[i];
        while (ni) {
            int j = __builtin_ctz(ni);
            if (j > i && (non[i] & non[j]) != 0) return false;
            ni &= ni - 1;
        }
    }
    return true;
}

static vector<uint32_t> get_qk_covs(int n, const vector<uint32_t>& adj) {
    uint32_t all = (1u << n) - 1;
    uint32_t np[20], npp[20];
    for (int i = 0; i < n; i++) {
        np[i] = (1u << i) | adj[i];
        uint32_t r = np[i], t = adj[i];
        while (t) {
            int v = __builtin_ctz(t);
            r |= adj[v];
            t &= t - 1;
        }
        npp[i] = r;
    }
    vector<uint32_t> covs;
    for (int i = 0; i < n; i++) {
        if (npp[i] == all) covs.push_back(np[i]);
        for (int j = i + 1; j < n; j++) {
            if (((adj[i] >> j) & 1) || ((adj[j] >> i) & 1)) continue;
            if ((npp[i] | npp[j]) == all) covs.push_back(np[i] | np[j]);
        }
    }
    return covs;
}

int main() {
    mt19937_64 rng(20261204);
    for (int n : {6, 7, 8, 9, 10, 12, 14}) {
        double global_min = 1.0;
        vector<uint32_t> best_adj;
        int evals = 0;
        for (int restart = 0; restart < 20; restart++) {
            // Initialize random alpha<=2 digraph
            vector<uint32_t> adj(n, 0);
            uint32_t non[20] = {0};
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; i++) for (int j = i+1; j < n; j++) pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            double p_non = (restart % 4) * 0.15;
            bool allow_digon = (restart % 2 == 1);
            for (auto [i, j] : pairs) {
                if ((double)(rng() % 1000) / 1000.0 < p_non && (non[i] & non[j]) == 0) {
                    non[i] |= (1u << j);
                    non[j] |= (1u << i);
                } else {
                    int r = rng() % (allow_digon ? 5 : 2);
                    if (r == 0) adj[i] |= (1u << j);
                    else if (r == 1) adj[j] |= (1u << i);
                    else if (r == 2) adj[i] |= (1u << j);
                    else if (r == 3) adj[j] |= (1u << i);
                    else { adj[i] |= (1u << j); adj[j] |= (1u << i); }
                }
            }
            vector<double> w;
            double cur = approx_wlqk(n, get_qk_covs(n, adj), w);
            evals++;
            if (cur < global_min) { global_min = cur; best_adj = adj; }

            // SA mutations preserving alpha <= 2
            for (int step = 0; step < 300; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                uint32_t old_u = adj[u], old_v = adj[v];
                int mode = rng() % (allow_digon ? 4 : 3);
                adj[u] &= ~(1u << v);
                adj[v] &= ~(1u << u);
                if (mode == 0) adj[u] |= (1u << v);
                else if (mode == 1) adj[v] |= (1u << u);
                else if (mode == 3) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                // mode == 2: non-edge; check alpha <= 2
                if (mode == 2 && !is_alpha_le_2(n, adj)) {
                    adj[u] = old_u; adj[v] = old_v;
                    continue;
                }
                double nxt = approx_wlqk(n, get_qk_covs(n, adj), w);
                evals++;
                double T = 0.02 * (1.0 - (double)step / 300.0) + 1e-4;
                if (nxt <= cur || (double)(rng() % 10000) / 10000.0 < exp((cur - nxt) / T)) {
                    cur = nxt;
                    if (cur < global_min) { global_min = cur; best_adj = adj; }
                } else {
                    adj[u] = old_u; adj[v] = old_v;
                }
            }
        }
        cout << "n=" << n << " evals=" << evals << " min_WLQK=" << fixed << setprecision(6) << global_min << " adj=[";
        for (int i = 0; i < n; i++) cout << best_adj[i] << (i+1<n ? "," : "");
        cout << "]\n";
    }
    return 0;
}
