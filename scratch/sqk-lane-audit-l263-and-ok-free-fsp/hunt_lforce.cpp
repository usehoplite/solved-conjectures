#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out_m[16]{};
    uint32_t in_m[16]{};
};

inline bool is_sf(const Digraph &D) {
    for (int i = 0; i < D.n; ++i) if (D.in_m[i] == 0) return false;
    return true;
}

inline bool is_sink_free(const Digraph &D) {
    for (int i = 0; i < D.n; ++i) if (D.out_m[i] == 0) return false;
    return true;
}

inline uint32_t closed_out(const Digraph &D, uint32_t mask) {
    uint32_t res = mask;
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        res |= D.out_m[u];
        m &= m - 1;
    }
    return res;
}

inline bool is_indep(const Digraph &D, uint32_t mask) {
    uint32_t m = mask;
    while (m) {
        int u = __builtin_ctz(m);
        if (D.out_m[u] & mask) return false;
        m &= m - 1;
    }
    return true;
}

inline bool is_qk(const Digraph &D, uint32_t mask) {
    if (!is_indep(D, mask)) return false;
    uint32_t c1 = closed_out(D, mask);
    uint32_t c2 = closed_out(D, c1);
    return c2 == ((1u << D.n) - 1u);
}

uint32_t sf_core_mask(const Digraph &D, uint32_t keep) {
    uint32_t S = keep;
    while (S) {
        uint32_t srcs = 0;
        uint32_t m = S;
        while (m) {
            int v = __builtin_ctz(m);
            if ((D.in_m[v] & S) == 0) srcs |= (1u << v);
            m &= m - 1;
        }
        if (!srcs) break;
        S &= ~srcs;
    }
    return S;
}

void enum_qks_sub(const Digraph &D, uint32_t sub_mask, vector<uint32_t> &out_qks, int max_qks = 2000) {
    out_qks.clear();
    if (sub_mask == 0) {
        out_qks.push_back(0);
        return;
    }
    int verts[16], k = 0;
    for (int i = 0; i < D.n; ++i) if ((sub_mask >> i) & 1) verts[k++] = i;
    uint32_t adj_m[16];
    for (int i = 0; i < k; ++i) {
        int u = verts[i];
        adj_m[i] = (D.out_m[u] | D.in_m[u] | (1u << u)) & sub_mask;
    }
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail) {
        if ((int)out_qks.size() >= max_qks) return;
        if (idx == k) {
            uint32_t c1 = cur;
            uint32_t m = cur;
            while (m) {
                int u = __builtin_ctz(m);
                c1 |= (D.out_m[u] & sub_mask);
                m &= m - 1;
            }
            uint32_t c2 = c1;
            m = c1;
            while (m) {
                int u = __builtin_ctz(m);
                c2 |= (D.out_m[u] & sub_mask);
                m &= m - 1;
            }
            if (c2 == sub_mask) out_qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, avail);
        int u = verts[idx];
        if ((avail >> u) & 1) {
            dfs(idx + 1, cur | (1u << u), avail & ~adj_m[idx]);
        }
    };
    dfs(0, 0, sub_mask);
}

bool has_out_kernel(const Digraph &D) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t adj[16];
    for (int i = 0; i < D.n; ++i) adj[i] = D.out_m[i] | D.in_m[i] | (1u << i);
    bool found = false;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail, uint32_t cov) {
        if (found) return;
        if (cov == full) { found = true; return; }
        if (idx == D.n) return;
        // Prune: even if we add all avail, can we cover full?
        uint32_t max_cov = cov | avail;
        uint32_t m = avail;
        while (m) {
            int u = __builtin_ctz(m);
            max_cov |= D.out_m[u];
            m &= m - 1;
        }
        if (max_cov != full) return;
        if ((avail >> idx) & 1) {
            dfs(idx + 1, cur | (1u << idx), avail & ~adj[idx], cov | (1u << idx) | D.out_m[idx]);
        }
        dfs(idx + 1, cur, avail & ~(1u << idx), cov);
    };
    dfs(0, 0, full, 0);
    return found;
}

// Generate L-Pure + L-Seed-S_v + L-Force (both peeled and unpeeled)
vector<uint32_t> gen_all_lifts(const Digraph &D) {
    uint32_t full = (1u << D.n) - 1u;
    unordered_set<uint32_t> S;
    vector<uint32_t> sub_qks;
    for (int v = 0; v < D.n; ++v) {
        uint32_t Av = (1u << v) | D.out_m[v];
        // L-Pure(v)
        uint32_t R = sf_core_mask(D, full & ~Av);
        enum_qks_sub(D, R, sub_qks);
        for (uint32_t qr : sub_qks) {
            uint32_t cand = (qr & D.in_m[v]) ? qr : (qr | (1u << v));
            if (is_qk(D, cand)) S.insert(cand);
        }
        // L-Seed-S_v(v)
        uint32_t rem = full & ~Av;
        uint32_t Sv = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int x = __builtin_ctz(m);
            if ((D.in_m[x] & rem) == 0) Sv |= (1u << x);
        }
        uint32_t Bv = Av | closed_out(D, Sv);
        uint32_t R2 = sf_core_mask(D, full & ~Bv);
        enum_qks_sub(D, R2, sub_qks);
        for (uint32_t qr : sub_qks) {
            uint32_t q0 = Sv | qr;
            uint32_t cand = (q0 & D.in_m[v]) ? q0 : (q0 | (1u << v));
            if (is_qk(D, cand)) S.insert(cand);
        }
        // L-Force(v) peeled & unpeeled
        uint32_t Bu = Av | D.in_m[v];
        uint32_t rem_u = full & ~Bu;
        uint32_t Ru = sf_core_mask(D, rem_u);
        enum_qks_sub(D, Ru, sub_qks);
        for (uint32_t qr : sub_qks) {
            uint32_t cand = qr | (1u << v);
            if (is_qk(D, cand)) S.insert(cand);
        }
        if (Ru != rem_u) {
            enum_qks_sub(D, rem_u, sub_qks);
            for (uint32_t qr : sub_qks) {
                uint32_t cand = qr | (1u << v);
                if (is_qk(D, cand)) S.insert(cand);
            }
        }
    }
    return vector<uint32_t>(S.begin(), S.end());
}

// Fast LP estimate of max t s.t. sum x_q = 1, sum |q| x_q <= n/2, cov_v >= t
// Using Multiplicative Weights Update on the dual (w_0..w_{n-1}, lam)
// Actually: check if there exists dual (w >= 0, sum w = 1, lam >= 0) with
// max_q (w(N^+[q]) - lam*(|q| - n/2)) < 0.5!
// Equivalently, MWU on primal/dual minimax of max_q min_{w, lam} ...
// Let's just do exact double-precision Frank-Wolfe / MWU for 150 iters:
// For fixed t=0.5, we want to minimize max_{v, sz} constraint violation:
//   cov_v(x) >= 0.5  <=>  0.5 - cov_v(x) <= 0
//   sz(x) <= n/2     <=>  (sz(x) - n/2) / n <= 0
double fsp_margin_mwu(const Digraph &D, const vector<uint32_t> &qks, int iters = 250) {
    if (qks.empty()) return -1.0;
    int m = qks.size();
    vector<uint32_t> c1(m);
    vector<int> sz(m);
    for (int i = 0; i < m; ++i) {
        c1[i] = closed_out(D, qks[i]);
        sz[i] = __builtin_popcount(qks[i]);
    }
    // Dual weights: w[0..n-1] for coverage, w[n] for size
    double w[17];
    for (int i = 0; i <= D.n; ++i) w[i] = 1.0 / (D.n + 1);
    double avg_cov[16]{};
    double avg_sz = 0.0;
    double best_dual_upper = 1e9;
    double eta = 0.5;
    for (int it = 1; it <= iters; ++it) {
        // Find best QK q maximizing sum_{v in c1[q]} w[v] - w[n] * (sz[q] - n/2.0)
        // Wait: loss vector for constraint i is:
        //   i < n: 0.5 - (v in c1[q])
        //   i = n: (sz[q] - n/2.0) / (n/2.0)
        // We want to MINIMIZE sum_i w[i] * loss_i(q)
        int best_q = 0;
        double best_val = 1e18;
        for (int q = 0; q < m; ++q) {
            double val = 0.0;
            for (int v = 0; v < D.n; ++v) {
                double lv = 0.5 - (((c1[q] >> v) & 1) ? 1.0 : 0.0);
                val += w[v] * lv;
            }
            double lsz = (sz[q] - 0.5 * D.n) / (0.5 * D.n);
            val += w[D.n] * lsz;
            if (val < best_val) { best_val = val; best_q = q; }
        }
        if (best_val > 0.0005) {
            // Certified dual separation! No distribution can achieve FSP!
            return -best_val;
        }
        // Update averages
        for (int v = 0; v < D.n; ++v) {
            avg_cov[v] += (((c1[best_q] >> v) & 1) ? 1.0 : 0.0);
        }
        avg_sz += sz[best_q];
        // Update weights
        double step = eta / sqrt((double)it);
        double sum_w = 0.0;
        for (int v = 0; v < D.n; ++v) {
            double lv = 0.5 - (((c1[best_q] >> v) & 1) ? 1.0 : 0.0);
            w[v] *= exp(step * lv);
            sum_w += w[v];
        }
        double lsz = (sz[best_q] - 0.5 * D.n) / (0.5 * D.n);
        w[D.n] *= exp(step * lsz);
        sum_w += w[D.n];
        for (int i = 0; i <= D.n; ++i) w[i] /= sum_w;
    }
    // Primal worst violation
    double worst = -1e9;
    for (int v = 0; v < D.n; ++v) worst = max(worst, 0.5 - avg_cov[v] / iters);
    worst = max(worst, (avg_sz / iters - 0.5 * D.n) / (0.5 * D.n));
    return -worst; // > 0 means feasible, < 0 means likely infeasible
}

void print_graph(const Digraph &D, double score) {
    cout << "CANDIDATE n=" << D.n << " score=" << score << " arcs=[";
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if ((D.out_m[u] >> v) & 1) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
        }
    }
    cout << "]" << endl;
}

Digraph make_p7_attach(int n, mt19937 &rng) {
    Digraph D; D.n = n;
    int jumps[3] = {1, 2, 4};
    for (int i = 0; i < 7; ++i)
        for (int d : jumps) {
            int j = (i + d) % 7;
            D.out_m[i] |= (1u << j); D.in_m[j] |= (1u << i);
        }
    for (int u = 7; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (u == v) continue;
            if (uniform_real_distribution<>(0, 1)(rng) < 0.25) {
                D.out_m[u] |= (1u << v); D.in_m[v] |= (1u << u);
            }
            if (v < 7 && uniform_real_distribution<>(0, 1)(rng) < 0.25) {
                D.out_m[v] |= (1u << u); D.in_m[u] |= (1u << v);
            }
        }
    }
    return D;
}

Digraph make_c3c3_attach(int n, mt19937 &rng) {
    Digraph D; D.n = n;
    for (int g = 0; g < 3; ++g) {
        int ng = (g + 1) % 3;
        for (int i = 0; i < 3; ++i) {
            int u = 3*g + i, v = 3*g + (i+1)%3;
            D.out_m[u] |= (1u << v); D.in_m[v] |= (1u << u);
            for (int j = 0; j < 3; ++j) {
                int w = 3*ng + j;
                D.out_m[u] |= (1u << w); D.in_m[w] |= (1u << u);
            }
        }
    }
    for (int u = 9; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (u == v) continue;
            if (uniform_real_distribution<>(0, 1)(rng) < 0.25) {
                D.out_m[u] |= (1u << v); D.in_m[v] |= (1u << u);
            }
            if (v < 9 && uniform_real_distribution<>(0, 1)(rng) < 0.25) {
                D.out_m[v] |= (1u << u); D.in_m[u] |= (1u << v);
            }
        }
    }
    return D;
}

int main() {
    mt19937 rng(20261205);
    int total_evals = 0;
    int ok_free_evals = 0;
    double global_min = 1e9;
    Digraph best_D;

    auto start_t = chrono::steady_clock::now();

    // Run SA restarts across diverse OK-free families (n = 9..13)
    for (int restart = 0; restart < 600; ++restart) {
        auto now = chrono::steady_clock::now();
        if (chrono::duration_cast<chrono::seconds>(now - start_t).count() >= 20) break;

        int mode = restart % 4;
        int n = 9 + (restart % 5); // 9..13
        Digraph D;
        if (mode == 0) {
            D = make_p7_attach(n, rng);
        } else if (mode == 1) {
            n = 11 + (restart % 3); // 11..13
            D = make_c3c3_attach(n, rng);
        } else if (mode == 2) {
            D.n = n;
            double p = 0.14 + 0.03 * (restart % 4);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    double r = uniform_real_distribution<>(0, 1)(rng);
                    if (r < p) { D.out_m[u] |= (1u << v); D.in_m[v] |= (1u << u); }
                    else if (r < 2*p) { D.out_m[v] |= (1u << u); D.in_m[u] |= (1u << v); }
                    else if (r < 2*p + 0.03) {
                        D.out_m[u] |= (1u << v); D.in_m[v] |= (1u << u);
                        D.out_m[v] |= (1u << u); D.in_m[u] |= (1u << v);
                    }
                }
            }
        } else {
            D = make_p7_attach(n, rng);
            int top = 7;
            for (int u = top; u < n; ++u) {
                uint32_t top_mask = (1u << top) - 1u;
                D.out_m[u] &= ~top_mask;
                for (int v = 0; v < top; ++v) D.in_m[v] &= ~(1u << u);
            }
            int u0 = top + (rng() % (n - top));
            int v0 = rng() % top;
            D.out_m[u0] |= (1u << v0); D.in_m[v0] |= (1u << u0);
        }
        // Ensure SF & sink-free
        for (int u = 0; u < n; ++u) {
            if (D.in_m[u] == 0) {
                int v = (u + 1 + rng() % (n - 1)) % n;
                D.out_m[v] |= (1u << u); D.in_m[u] |= (1u << v);
            }
            if (D.out_m[u] == 0) {
                int v = (u + 1 + rng() % (n - 1)) % n;
                D.out_m[u] |= (1u << v); D.in_m[v] |= (1u << u);
            }
        }

        double cur_score = 1.0;
        if (!has_out_kernel(D)) {
            auto qks = gen_all_lifts(D);
            cur_score = fsp_margin_mwu(D, qks, 150);
            ok_free_evals++;
        } else {
            cur_score = 0.5;
        }

        for (int step = 0; step < 250; ++step) {
            Digraph D2 = D;
            int flips = 1 + (rng() % 2);
            for (int f = 0; f < flips; ++f) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                D2.out_m[u] ^= (1u << v);
                D2.in_m[v] ^= (1u << u);
            }
            if (!is_sf(D2) || !is_sink_free(D2)) continue;
            total_evals++;
            bool ok = has_out_kernel(D2);
            double sc;
            if (ok) {
                sc = 0.4 + 0.05 * uniform_real_distribution<>(0, 1)(rng);
            } else {
                ok_free_evals++;
                auto qks = gen_all_lifts(D2);
                sc = fsp_margin_mwu(D2, qks, 150);
                if (sc < global_min) {
                    global_min = sc;
                    best_D = D2;
                    if (sc < 0.0) {
                        // Double check with 800 iters
                        double sc2 = fsp_margin_mwu(D2, qks, 800);
                        if (sc2 < 0.0) {
                            print_graph(D2, sc2);
                            cout << "DONE: Found certified negative margin! total_evals=" << total_evals << " ok_free=" << ok_free_evals << endl;
                            return 0;
                        }
                    }
                }
            }
            double temp = 0.05 * (1.0 - (double)step / 250.0) + 0.002;
            if (sc < cur_score || uniform_real_distribution<>(0, 1)(rng) < exp((cur_score - sc) / temp)) {
                D = D2;
                cur_score = sc;
            }
        }
    }
    cout << "Finished SA: total_evals=" << total_evals << " ok_free_evals=" << ok_free_evals << " global_min=" << global_min << endl;
    if (global_min < 1e8) print_graph(best_D, global_min);
    return 0;
}
