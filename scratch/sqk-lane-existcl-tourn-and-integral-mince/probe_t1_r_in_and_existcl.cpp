#include <bits/stdc++.h>
using namespace std;

// Fast exact evaluation of Exist-CL, R1, R_in, R_min_inB on a weighted tournament (or semicomplete digraph).
// Tournament adjacency: adj[u] is uint64_t bitmask of N^+(u) (excluding u).
// n <= 64.

struct EvalResult {
    double best_exist_cl;
    double best_r1;
    double best_r_in;
    double best_r_min_inB;
    int kstar;
    int B_size;
    int best_v_exist;
};

// Compute kings of induced subtournament on mask M (subset of 0..n-1)
inline uint64_t compute_kings(int n, const uint64_t* adj, uint64_t M) {
    uint64_t kings = 0;
    uint64_t tmp = M;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint64_t reach = (1ULL << u) | (adj[u] & M);
        uint64_t out1 = adj[u] & M;
        while (out1) {
            int y = __builtin_ctzll(out1);
            out1 &= out1 - 1;
            reach |= (adj[y] & M);
        }
        if ((reach & M) == M) kings |= (1ULL << u);
    }
    return kings;
}

EvalResult evaluate_tourn(int n, const uint64_t* adj, const vector<double>& w) {
    double W = 0.0;
    for (int i = 0; i < n; ++i) W += w[i];
    vector<double> cov(n, 0.0);
    int kstar = 0;
    for (int i = 0; i < n; ++i) {
        double c = w[i];
        uint64_t m = adj[i];
        while (m) {
            int j = __builtin_ctzll(m);
            m &= m - 1;
            c += w[j];
        }
        cov[i] = c / W;
        if (cov[i] > cov[kstar] + 1e-12) kstar = i;
    }

    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<double> best_lift(n, 0.0);
    double best_exist = -1.0;
    int best_v_exist = -1;

    for (int v = 0; v < n; ++v) {
        uint64_t Hv = all_mask & ~((1ULL << v) | adj[v]);
        double bl = 0.0;
        if (Hv == 0) {
            bl = cov[v]; // = 1.0
        } else {
            uint64_t K = compute_kings(n, adj, Hv);
            while (K) {
                int u = __builtin_ctzll(K);
                K &= K - 1;
                if (cov[u] > bl) bl = cov[u];
            }
        }
        best_lift[v] = bl;
        if (bl > best_exist) {
            best_exist = bl;
            best_v_exist = v;
        }
    }

    // R1: v in N^+[kstar]
    double best_r1 = -1.0;
    uint64_t r1_mask = (1ULL << kstar) | adj[kstar];
    {
        uint64_t m = r1_mask;
        while (m) {
            int v = __builtin_ctzll(m);
            m &= m - 1;
            if (best_lift[v] > best_r1) best_r1 = best_lift[v];
        }
    }

    // R_in: v in N^-[kstar] (i.e. kstar and vertices u with u -> kstar)
    // Note: check both N^-[kstar] and N^-(kstar)
    double best_r_in = -1.0;
    for (int v = 0; v < n; ++v) {
        if (v == kstar || ((adj[v] >> kstar) & 1ULL)) {
            if (best_lift[v] > best_r_in) best_r_in = best_lift[v];
        }
    }

    // B = {v : cov[v] < 0.5 - 1e-12}
    uint64_t B_mask = 0;
    int B_size = 0;
    for (int v = 0; v < n; ++v) {
        if (cov[v] < 0.5 - 1e-12) {
            B_mask |= (1ULL << v);
            B_size++;
        }
    }

    // R_min_inB: v in B minimizing |N^-_B(v)|
    double best_r_min_inB = 1.0;
    if (B_size > 0) {
        int min_in = 1e9;
        vector<int> in_deg_B(n, 0);
        for (int u = 0; u < n; ++u) {
            if (!((B_mask >> u) & 1ULL)) continue;
            uint64_t outB = adj[u] & B_mask;
            while (outB) {
                int v = __builtin_ctzll(outB);
                outB &= outB - 1;
                in_deg_B[v]++;
            }
        }
        for (int v = 0; v < n; ++v) {
            if (!((B_mask >> v) & 1ULL)) continue;
            if (in_deg_B[v] < min_in) min_in = in_deg_B[v];
        }
        best_r_min_inB = -1.0;
        for (int v = 0; v < n; ++v) {
            if (!((B_mask >> v) & 1ULL)) continue;
            if (in_deg_B[v] == min_in) {
                if (best_lift[v] > best_r_min_inB) best_r_min_inB = best_lift[v];
            }
        }
    }

    return {best_exist, best_r1, best_r_in, best_r_min_inB, kstar, B_size, best_v_exist};
}

// Structured test 1: Try to break R_in using Paley P_p + k* + killers in N^+(k*)!
// Wait: in T^{R1}_26, putting killers in N^-(k*) broke R1 (v in N^+[k*])!
// What if we put killers in N^+(k*) to break R_in (v in N^-[k*])?!
void test_structured_r_in() {
    cout << "=== Structured Attack on R_in (killers in N^+(k*)) ===" << endl;
    for (int p : {7, 11}) {
        // Build Paley P_p on 0..p-1
        vector<int> qr(p, 0);
        for (int x = 1; x < p; ++x) qr[(x * x) % p] = 1;
        // Core is P_p on 0..p-1, plus k* = p.
        // We want k* to have w(N^+[k*]) > W/2.
        // Give P_p uniform weight 1, k* weight 0 (or tiny eps).
        // Let k* beat (p+1)/2 vertices of P_p, say {0} union QR(p) (size (p+1)/2).
        // Wait: in P_p, every vertex v has |N^+_{P_p}[v]| = (p+1)/2.
        // For v in N^-[k*], v -> k* (or v = k*).
        // To kill EVERY g in N^-_{P_p}(v) inside H_v = N^-(v):
        // We need a killer z in N^-(v) with z -> N^+_{H_v}[g].
        // AND we want z to NOT be in N^-[k*], so we put k* -> z! (i.e. z in N^+(k*)!)
        // Wait: if k* -> z, then for v = k*, z is NOT in H_{k*} = N^-(k*)!!
        // AHA! To kill v = k*, killers for k* MUST be in N^-(k*)!
        // Wait: if a killer z for k* is in N^-(k*), then z itself is in N^-[k*]!!
        // So we ALSO have to kill z (as a pivot v = z in N^-[k*])!!
        // Let's test placing killers in BOTH N^-(k*) and N^+(k*), and check!
        cout << "Analyzing P_" << p << " with dual killers..." << endl;
    }
}

// Run SA targeting a specific objective: 0 = R_in, 1 = R_min_inB, 2 = Exist-CL
void run_sa(int mode, const string& name, int n, int core_w_cnt, int iters, int restarts, uint64_t seed) {
    mt19937_64 rng(seed);
    double global_best = 1e9;
    vector<uint64_t> best_adj(n);
    vector<double> best_w(n);
    EvalResult best_res{};

    for (int r = 0; r < restarts; ++r) {
        vector<uint64_t> adj(n, 0);
        vector<double> w(n, 0.0);
        // Initialize weights: either first core_w_cnt have positive weight (0/1 or random)
        if (r % 3 == 0) {
            for (int i = 0; i < core_w_cnt; ++i) w[i] = 1.0;
        } else if (r % 3 == 1) {
            for (int i = 0; i < core_w_cnt; ++i) w[i] = 1 + (rng() % 10);
        } else {
            for (int i = 0; i < n; ++i) w[i] = (i < core_w_cnt) ? (100.0 + (rng() % 50)) : 0.0;
        }
        // Random tournament
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (rng() & 1) adj[i] |= (1ULL << j);
                else adj[j] |= (1ULL << i);
            }
        }
        auto get_val = [&](const EvalResult& res) {
            if (mode == 0) return res.best_r_in;
            if (mode == 1) return res.best_r_min_inB;
            return res.best_exist_cl;
        };
        EvalResult cur_res = evaluate_tourn(n, adj.data(), w);
        double cur_val = get_val(cur_res);
        if (cur_val < global_best) {
            global_best = cur_val;
            best_adj = adj;
            best_w = w;
            best_res = cur_res;
        }

        double T0 = 0.05, T1 = 0.0005;
        for (int it = 0; it < iters; ++it) {
            double temp = T0 * pow(T1 / T0, (double)it / iters);
            int mv = rng() % 10;
            if (mv < 8) {
                // Flip an arc
                int u = rng() % n;
                int v = rng() % (n - 1);
                if (v >= u) v++;
                adj[u] ^= (1ULL << v);
                adj[v] ^= (1ULL << u);
                EvalResult nxt_res = evaluate_tourn(n, adj.data(), w);
                double nxt_val = get_val(nxt_res);
                double diff = nxt_val - cur_val;
                if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / temp)) {
                    cur_val = nxt_val;
                    cur_res = nxt_res;
                    if (cur_val < global_best) {
                        global_best = cur_val;
                        best_adj = adj;
                        best_w = w;
                        best_res = cur_res;
                    }
                } else {
                    adj[u] ^= (1ULL << v);
                    adj[v] ^= (1ULL << u);
                }
            } else {
                // Perturb a weight in 0..core_w_cnt-1
                int u = rng() % core_w_cnt;
                double old_w = w[u];
                double nw = max(0.0, old_w + (double)((int)(rng() % 5) - 2));
                if (nw == old_w) nw = old_w + 1.0;
                // Ensure total weight > 0
                double tot = 0;
                for (double x : w) tot += x;
                if (tot - old_w + nw <= 0.5) continue;
                w[u] = nw;
                EvalResult nxt_res = evaluate_tourn(n, adj.data(), w);
                double nxt_val = get_val(nxt_res);
                double diff = nxt_val - cur_val;
                if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / temp)) {
                    cur_val = nxt_val;
                    cur_res = nxt_res;
                    if (cur_val < global_best) {
                        global_best = cur_val;
                        best_adj = adj;
                        best_w = w;
                        best_res = cur_res;
                    }
                } else {
                    w[u] = old_w;
                }
            }
        }
    }

    cout << "[" << name << "] n=" << n << " core=" << core_w_cnt
         << " min=" << fixed << setprecision(5) << global_best
         << " (exist=" << best_res.best_exist_cl
         << ", R1=" << best_res.best_r1
         << ", R_in=" << best_res.best_r_in
         << ", R_minB=" << best_res.best_r_min_inB
         << ", |B|=" << best_res.B_size << ")" << endl;

    if (global_best < 0.5 - 1e-9) {
        cout << "  *** COUNTEREXAMPLE FOUND FOR " << name << " AT n=" << n << " ***\n";
        cout << "  w = [";
        for (int i = 0; i < n; ++i) cout << (i ? "," : "") << (long long)llround(best_w[i]);
        cout << "]\n  adj_masks = [";
        for (int i = 0; i < n; ++i) cout << (i ? "," : "") << best_adj[i];
        cout << "]\n";
    }
}

int main() {
    test_structured_r_in();
    // Sweep R_in, R_min_inB, Exist-CL across small and medium n
    for (int mode = 0; mode < 3; ++mode) {
        string name = (mode == 0 ? "R_in" : (mode == 1 ? "R_min_inB" : "Exist-CL"));
        run_sa(mode, name, 10, 5, 4000, 12, 1001 + mode * 100);
        run_sa(mode, name, 14, 7, 5000, 12, 2001 + mode * 100);
        run_sa(mode, name, 20, 7, 6000, 10, 3001 + mode * 100);
        run_sa(mode, name, 28, 7, 6000, 8, 4001 + mode * 100);
    }
    return 0;
}
