#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];

    Digraph(int n_ = 0) : n(n_) {
        for (int i = 0; i < 20; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_sc() const {
        uint32_t all = (1u << n) - 1u;
        for (int s = 0; s < n; ++s) {
            uint32_t vis = 1u << s, q = 1u << s;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                uint32_t nxt = out[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            if (vis != all) return false;
        }
        return true;
    }
    bool alpha_le_2() const {
        uint32_t all = (1u << n) - 1u;
        for (int u = 0; u < n; ++u) {
            uint32_t non_u = all & ~(out[u] | in[u] | (1u << u));
            uint32_t m = non_u;
            while (m) {
                int v = __builtin_ctz(m);
                m &= m - 1;
                if (v <= u) continue;
                uint32_t non_uv = non_u & ~(out[v] | in[v] | (1u << v));
                if (non_uv) return false;
            }
        }
        return true;
    }
};

struct EvalResult {
    bool valid_his = false;
    double min_max_phi_qk = 1.0;
    double min_max_qk = 1.0;
    double min_his_margin = -1.0;
    int v_qk_count = 0;
    int nonqk_edges = 0;
    int one_qks = 0;
    vector<double> best_w;
};

EvalResult evaluate_digraph(const Digraph& D, int iters = 180) {
    EvalResult res;
    int n = D.n;
    uint32_t all = (1u << n) - 1u;

    uint32_t reach2[20];
    for (int u = 0; u < n; ++u) {
        uint32_t r = (1u << u) | D.out[u];
        uint32_t m = D.out[u];
        while (m) {
            int x = __builtin_ctz(m);
            m &= m - 1;
            r |= D.out[x];
        }
        reach2[u] = r;
    }

    uint32_t mqk[20] = {0};
    bool is_1qk[20] = {false};
    uint32_t vqk_mask = 0;
    vector<pair<int,int>> is_pairs;
    vector<uint32_t> is_out;

    for (int u = 0; u < n; ++u) {
        if (reach2[u] == all) {
            is_1qk[u] = true;
            res.one_qks++;
            vqk_mask |= (1u << u);
        }
        is_pairs.push_back({u, -1});
        is_out.push_back(D.out[u]);
    }
    for (int u = 0; u < n; ++u) {
        uint32_t non_u = all & ~(D.out[u] | D.in[u] | (1u << u));
        uint32_t m = non_u;
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (v <= u) continue;
            is_pairs.push_back({u, v});
            is_out.push_back((D.out[u] | D.out[v]) & ~((1u << u) | (1u << v)));
            if ((reach2[u] | reach2[v]) == all) {
                mqk[u] |= (1u << v);
                mqk[v] |= (1u << u);
                vqk_mask |= (1u << u) | (1u << v);
            } else {
                res.nonqk_edges++;
            }
        }
    }
    res.v_qk_count = __builtin_popcount(vqk_mask);
    if (vqk_mask == 0) return res;

    vector<uint32_t> qk_nplus;
    for (int u = 0; u < n; ++u) {
        if (is_1qk[u]) qk_nplus.push_back((1u << u) | D.out[u]);
        uint32_t m = mqk[u];
        while (m) {
            int v = __builtin_ctz(m);
            m &= m - 1;
            if (v > u) qk_nplus.push_back((1u << u) | (1u << v) | D.out[u] | D.out[v]);
        }
    }

    vector<double> w(n, 1.0 / n);
    double best_phi = 1.0;
    bool found_his = false;
    vector<double> best_w;

    auto run_opt = [&](vector<double> w0, double lambda_phi) {
        vector<double> cur = w0;
        for (int it = 0; it < iters; ++it) {
            double step = 0.25 / sqrt(1.0 + 0.15 * it);
            double worst_viol = -1e9;
            int worst_idx = -1;
            for (int i = 0; i < (int)is_pairs.size(); ++i) {
                int u = is_pairs[i].first, v = is_pairs[i].second;
                double wS = cur[u] + (v >= 0 ? cur[v] : 0.0);
                double wOut = 0.0;
                uint32_t om = is_out[i];
                while (om) { int x = __builtin_ctz(om); om &= om - 1; wOut += cur[x]; }
                double viol = wS - wOut;
                if (viol > worst_viol) {
                    worst_viol = viol;
                    worst_idx = i;
                }
            }

            double max_phi = -1.0;
            int max_v = -1;
            for (int v = 0; v < n; ++v) {
                if (!((vqk_mask >> v) & 1u)) continue;
                double val = cur[v];
                uint32_t m = D.out[v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; val += cur[x]; }
                m = mqk[v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; val += 0.5 * cur[x]; }
                if (val > max_phi) {
                    max_phi = val;
                    max_v = v;
                }
            }

            if (worst_viol < -1e-6) {
                found_his = true;
                if (max_phi < best_phi) {
                    best_phi = max_phi;
                    best_w = cur;
                    res.min_his_margin = -worst_viol;
                }
            }

            vector<double> g(n, 0.0);
            if (worst_viol >= -1e-4) {
                int u = is_pairs[worst_idx].first, v = is_pairs[worst_idx].second;
                g[u] += 1.0;
                if (v >= 0) g[v] += 1.0;
                uint32_t om = is_out[worst_idx];
                while (om) { int x = __builtin_ctz(om); om &= om - 1; g[x] -= 1.0; }
            }
            if (worst_viol < 0.01 && max_v >= 0) {
                g[max_v] += lambda_phi;
                uint32_t m = D.out[max_v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; g[x] += lambda_phi; }
                m = mqk[max_v];
                while (m) { int x = __builtin_ctz(m); m &= m - 1; g[x] += 0.5 * lambda_phi; }
            }
            double mx = -1e18;
            for (int i = 0; i < n; ++i) {
                double z = log(max(cur[i], 1e-12)) - step * g[i];
                if (z > mx) mx = z;
                cur[i] = z;
            }
            double sum = 0.0;
            for (int i = 0; i < n; ++i) {
                cur[i] = exp(cur[i] - mx);
                sum += cur[i];
            }
            for (int i = 0; i < n; ++i) cur[i] /= sum;
        }
    };

    run_opt(w, 0.6);
    run_opt(w, 1.5);

    if (found_his) {
        res.valid_his = true;
        res.min_max_phi_qk = best_phi;
        res.best_w = best_w;
        double mxq = 0.0;
        for (uint32_t mask : qk_nplus) {
            double s = 0.0;
            uint32_t m = mask;
            while (m) { int x = __builtin_ctz(m); m &= m - 1; s += best_w[x]; }
            if (s > mxq) mxq = s;
        }
        res.min_max_qk = mxq;
    }
    return res;
}

Digraph random_a2(int n, bool oriented, mt19937& rng) {
    Digraph D(n);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (rng() & 1) D.add_arc(i, j);
            else D.add_arc(j, i);
            if (!oriented && (rng() % 8 == 0)) {
                D.add_arc(i, j);
                D.add_arc(j, i);
            }
        }
    }
    int tries = n * n;
    for (int t = 0; t < tries; ++t) {
        int u = rng() % n, v = rng() % n;
        if (u == v || !D.has_arc(u, v)) continue;
        bool had_rev = D.has_arc(v, u);
        D.del_arc(u, v);
        if (had_rev) D.del_arc(v, u);
        if (!D.alpha_le_2() || !D.is_sc()) {
            D.add_arc(u, v);
            if (had_rev) D.add_arc(v, u);
        }
    }
    return D;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937 rng(20261204);

    vector<pair<int,bool>> configs = {
        {7, true}, {8, true}, {9, true}, {10, true}, {11, true}, {12, true},
        {8, false}, {10, false}, {12, false}
    };

    double global_best_phi = 1.0;
    Digraph global_best_D;
    EvalResult global_best_res;
    int total_his_evals = 0;
    int total_vqk_lt_n = 0;

    for (auto [n, oriented] : configs) {
        double best_phi = 1.0;
        int his_cnt = 0;
        int sok0_cnt = 0;
        int vqk_lt_n_cnt = 0;
        Digraph best_D(n);
        EvalResult best_R;

        int restarts = (n <= 9) ? 16 : 8;
        int steps = (n <= 9) ? 250 : 120;

        for (int r = 0; r < restarts; ++r) {
            Digraph D = random_a2(n, oriented, rng);
            if (!D.is_sc() || !D.alpha_le_2()) continue;
            EvalResult cur = evaluate_digraph(D, 120);
            double cur_score = cur.valid_his ? cur.min_max_phi_qk : (2.0 - 0.01 * cur.nonqk_edges);

            for (int st = 0; st < steps; ++st) {
                Digraph cand = D;
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                int op = rng() % 3;
                if (op == 0) {
                    if (cand.has_arc(u, v) && !cand.has_arc(v, u)) {
                        cand.del_arc(u, v); cand.add_arc(v, u);
                    } else if (cand.has_arc(v, u) && !cand.has_arc(u, v)) {
                        cand.del_arc(v, u); cand.add_arc(u, v);
                    } else {
                        cand.add_arc(u, v);
                    }
                } else if (op == 1) {
                    if (cand.has_arc(u, v) || cand.has_arc(v, u)) {
                        cand.del_arc(u, v); cand.del_arc(v, u);
                    } else {
                        cand.add_arc(u, v);
                    }
                } else {
                    if (!oriented) {
                        if (cand.has_arc(u, v)) cand.del_arc(u, v);
                        else cand.add_arc(u, v);
                    } else {
                        if (cand.has_arc(u, v)) { cand.del_arc(u, v); cand.add_arc(v, u); }
                        else { cand.del_arc(v, u); cand.add_arc(u, v); }
                    }
                }
                if (!cand.is_sc() || !cand.alpha_le_2()) continue;
                EvalResult er = evaluate_digraph(cand, 120);
                if (er.valid_his) {
                    his_cnt++;
                    total_his_evals++;
                    if (er.one_qks == 0) sok0_cnt++;
                    if (er.v_qk_count < n) { vqk_lt_n_cnt++; total_vqk_lt_n++; }
                    if (er.min_max_phi_qk < best_phi) {
                        best_phi = er.min_max_phi_qk;
                        best_D = cand;
                        best_R = er;
                    }
                }
                double cand_score = er.valid_his ? er.min_max_phi_qk : (2.0 - 0.01 * er.nonqk_edges);
                double temp = 0.03 * (1.0 - (double)st / steps) + 0.002;
                if (cand_score < cur_score || exp((cur_score - cand_score) / temp) > (double)(rng() % 10000) / 10000.0) {
                    D = cand;
                    cur = er;
                    cur_score = cand_score;
                }
            }
        }

        if (best_phi < global_best_phi) {
            global_best_phi = best_phi;
            global_best_D = best_D;
            global_best_res = best_R;
        }
        cout << "n=" << setw(2) << n << (oriented ? " ori" : " dig")
             << " | his_evals=" << setw(4) << his_cnt
             << " | 1qk0=" << setw(4) << sok0_cnt
             << " | vqk<n=" << setw(4) << vqk_lt_n_cnt
             << " | min_PhiQK=" << fixed << setprecision(5) << best_phi
             << " | nonQK_e=" << best_R.nonqk_edges
             << " | maxQK=" << setprecision(5) << best_R.min_max_qk << "\n";
    }

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "TOTAL his_evals=" << total_his_evals << " vqk<n=" << total_vqk_lt_n
         << " global_min_PhiQK=" << fixed << setprecision(6) << global_best_phi
         << " elapsed=" << setprecision(2) << sec << "s\n";

    if (global_best_phi < 0.55) {
        cout << "BEST WITNESS n=" << global_best_D.n << " PhiQK=" << global_best_phi
             << " vqk=" << global_best_res.v_qk_count << " nonQK_e=" << global_best_res.nonqk_edges
             << " his_margin=" << global_best_res.min_his_margin << "\nARCS:";
        for (int u = 0; u < global_best_D.n; ++u)
            for (int v = 0; v < global_best_D.n; ++v)
                if (global_best_D.has_arc(u, v)) cout << " (" << u << "," << v << ")";
        cout << "\nW:";
        for (double x : global_best_res.best_w) cout << " " << setprecision(6) << x;
        cout << "\n";
    }
    return 0;
}
