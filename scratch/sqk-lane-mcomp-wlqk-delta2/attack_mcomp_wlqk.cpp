#include <bits/stdc++.h>
using namespace std;

static inline void compute_npp_in(int n, const uint32_t* adj, uint32_t* in_adj, uint32_t* npp) {
    for (int i = 0; i < n; ++i) in_adj[i] = 0;
    for (int u = 0; u < n; ++u) {
        uint32_t a = adj[u];
        while (a) {
            int v = __builtin_ctz(a);
            in_adj[v] |= (1u << u);
            a &= a - 1;
        }
    }
    for (int u = 0; u < n; ++u) {
        uint32_t m = (1u << u) | adj[u];
        uint32_t a = adj[u];
        while (a) {
            int v = __builtin_ctz(a);
            m |= adj[v];
            a &= a - 1;
        }
        npp[u] = m;
    }
}

static void enum_qks_rec(int idx, int n, uint32_t full, uint32_t cur, uint32_t blocked, uint32_t dom,
                         const uint32_t* adj_both, const uint32_t* npp, const uint32_t* suf_npp,
                         vector<uint32_t>& out, int limit = 4096) {
    if ((int)out.size() >= limit) return;
    if ((dom | suf_npp[idx]) != full) return;
    if (idx == n) {
        if (dom == full) out.push_back(cur);
        return;
    }
    if (!((blocked >> idx) & 1u)) {
        enum_qks_rec(idx + 1, n, full, cur | (1u << idx), blocked | adj_both[idx],
                     dom | npp[idx], adj_both, npp, suf_npp, out, limit);
    }
    enum_qks_rec(idx + 1, n, full, cur, blocked, dom, adj_both, npp, suf_npp, out, limit);
}

static vector<uint32_t> get_mcomp(int n, const uint32_t* adj) {
    uint32_t full = (1u << n) - 1;
    uint32_t in_adj[20], npp[20];
    compute_npp_in(n, adj, in_adj, npp);

    vector<uint32_t> res;
    res.reserve(64);
    uint32_t sub_adj[20], sub_in[20], sub_npp[20], sub_both[20], suf_npp[21];
    int verts[20];
    vector<uint32_t> sub_qks;

    for (int u = 0; u < n; ++u) {
        uint32_t M_mask = full ^ ((1u << u) | adj[u] | in_adj[u]);
        int k = 0;
        uint32_t tmp = M_mask;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            verts[k++] = v;
            tmp &= tmp - 1;
        }
        if (k == 0) {
            if (npp[u] == full) res.push_back(1u << u);
            continue;
        }
        for (int i = 0; i < k; ++i) {
            uint32_t m = 0;
            uint32_t av = adj[verts[i]];
            for (int j = 0; j < k; ++j) {
                if ((av >> verts[j]) & 1u) m |= (1u << j);
            }
            sub_adj[i] = m;
        }
        compute_npp_in(k, sub_adj, sub_in, sub_npp);
        for (int i = 0; i < k; ++i) sub_both[i] = (1u << i) | sub_adj[i] | sub_in[i];
        suf_npp[k] = 0;
        for (int i = k - 1; i >= 0; --i) suf_npp[i] = suf_npp[i + 1] | sub_npp[i];
        sub_qks.clear();
        enum_qks_rec(0, k, (1u << k) - 1, 0, 0, 0, sub_both, sub_npp, suf_npp, sub_qks, 2048);
        for (uint32_t sq : sub_qks) {
            uint32_t Q = (1u << u);
            uint32_t dom = npp[u];
            uint32_t t = sq;
            while (t) {
                int i = __builtin_ctz(t);
                int v = verts[i];
                Q |= (1u << v);
                dom |= npp[v];
                t &= t - 1;
            }
            if (dom == full) res.push_back(Q);
        }
    }
    sort(res.begin(), res.end());
    res.erase(unique(res.begin(), res.end()), res.end());
    return res;
}

static bool is_source_free(int n, const uint32_t* adj) {
    uint32_t has_in = 0;
    for (int u = 0; u < n; ++u) has_in |= adj[u];
    return has_in == ((1u << n) - 1);
}

static double estimate_wlqk(int n, const uint32_t* adj, const vector<uint32_t>& mcomp, int& min_cov_cnt) {
    int m = (int)mcomp.size();
    if (m == 0) { min_cov_cnt = 0; return 0.0; }
    vector<uint32_t> cov(m);
    int cnt[20] = {0};
    for (int j = 0; j < m; ++j) {
        uint32_t Q = mcomp[j];
        uint32_t npQ = Q;
        uint32_t t = Q;
        while (t) {
            int u = __builtin_ctz(t);
            npQ |= adj[u];
            t &= t - 1;
        }
        cov[j] = npQ;
        for (int v = 0; v < n; ++v) if ((npQ >> v) & 1u) cnt[v]++;
    }
    min_cov_cnt = m;
    for (int v = 0; v < n; ++v) min_cov_cnt = min(min_cov_cnt, cnt[v]);
    if (min_cov_cnt == 0) return 0.0;

    double w[20];
    for (int v = 0; v < n; ++v) w[v] = 1.0 / n;
    double best_upper = 1.0;
    double w_sum[20] = {0.0};
    int T = 200;
    double eta = 0.25;
    for (int t = 1; t <= T; ++t) {
        int best_j = 0;
        double best_val = -1.0;
        for (int j = 0; j < m; ++j) {
            double s = 0.0;
            uint32_t c = cov[j];
            while (c) {
                int v = __builtin_ctz(c);
                s += w[v];
                c &= c - 1;
            }
            if (s > best_val) { best_val = s; best_j = j; }
        }
        if (best_val < best_upper) best_upper = best_val;
        for (int v = 0; v < n; ++v) w_sum[v] += w[v];
        uint32_t c = cov[best_j];
        double sum_w = 0.0;
        double step = eta / sqrt((double)t);
        for (int v = 0; v < n; ++v) {
            if ((c >> v) & 1u) w[v] *= exp(-step);
            else w[v] *= exp(step);
            sum_w += w[v];
        }
        for (int v = 0; v < n; ++v) w[v] /= sum_w;
    }
    double avg_max = 0.0;
    for (int j = 0; j < m; ++j) {
        double s = 0.0;
        uint32_t c = cov[j];
        while (c) {
            int v = __builtin_ctz(c);
            s += w_sum[v];
            c &= c - 1;
        }
        if (s / T > avg_max) avg_max = s / T;
    }
    return min(best_upper, avg_max);
}

static void print_graph(const char* tag, int n, const uint32_t* adj, double val, int mc_sz, int min_cov) {
    cout << "[" << tag << "] n=" << n << " val=" << fixed << setprecision(5) << val
         << " |MComp|=" << mc_sz << " min_cov=" << min_cov << " adj=[";
    for (int i = 0; i < n; ++i) cout << adj[i] << (i + 1 == n ? "" : ",");
    cout << "]" << endl;
}

int main() {
    mt19937 rng(42);
    auto run_sa = [&](int n, bool allow_digons, int mode, int restarts, int steps, const char* label,
                      const vector<uint32_t>* init_g = nullptr, int fix_prefix = 0) {
        double best_val = 1.0;
        uint32_t best_adj[20] = {0};
        int best_mc_sz = 999, best_min_cov = 999;

        for (int r = 0; r < restarts; ++r) {
            uint32_t adj[20] = {0};
            if (init_g) {
                for (int i = 0; i < (int)init_g->size(); ++i) adj[i] = (*init_g)[i];
                for (int i = 0; i < n; ++i) {
                    for (int j = 0; j < n; ++j) if (i != j) {
                        if (i < fix_prefix && j < fix_prefix) continue;
                        if (rng() % 3 == 0) {
                            if (!allow_digons && ((adj[j] >> i) & 1u)) continue;
                            adj[i] |= (1u << j);
                        }
                    }
                }
            } else {
                double p = 0.25 + 0.35 * ((r % 5) / 4.0);
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        double x = (rng() % 10000) / 10000.0;
                        if (allow_digons) {
                            if (x < p) adj[i] |= (1u << j);
                            double y = (rng() % 10000) / 10000.0;
                            if (y < p) adj[j] |= (1u << i);
                        } else {
                            if (x < p) adj[i] |= (1u << j);
                            else if (x < 2 * p) adj[j] |= (1u << i);
                        }
                    }
                }
            }
            for (int v = 0; v < n; ++v) {
                bool has = false;
                for (int u = 0; u < n; ++u) if ((adj[u] >> v) & 1u) { has = true; break; }
                if (!has) {
                    int u = (v + 1 + rng() % (n - 1)) % n;
                    adj[u] |= (1u << v);
                    if (!allow_digons) adj[v] &= ~(1u << u);
                }
            }

            auto eval_obj = [&](const uint32_t* a, double& val, int& mc_sz, int& min_cov) -> double {
                auto mc = get_mcomp(n, a);
                mc_sz = (int)mc.size();
                val = estimate_wlqk(n, a, mc, min_cov);
                if (val < 0.4999) return -100.0 + val;
                if (mode == 0) return val;
                if (mode == 1) return (double)min_cov / max(1, mc_sz) + 0.05 * val + 0.005 * mc_sz;
                return val + 0.02 * mc_sz;
            };

            double cur_val; int cur_mc, cur_cov;
            double cur_obj = eval_obj(adj, cur_val, cur_mc, cur_cov);
            if (cur_val < best_val) {
                best_val = cur_val; best_mc_sz = cur_mc; best_min_cov = cur_cov;
                memcpy(best_adj, adj, sizeof(adj));
                if (cur_val < 0.4999) {
                    print_graph(label, n, adj, cur_val, cur_mc, cur_cov);
                    return;
                }
            }

            for (int s = 0; s < steps; ++s) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u < fix_prefix && v < fix_prefix) continue;
                uint32_t old_u = adj[u], old_v = adj[v];
                int move = rng() % 3;
                if (!allow_digons) {
                    bool uv = (adj[u] >> v) & 1u;
                    bool vu = (adj[v] >> u) & 1u;
                    if (move == 0) {
                        if (uv) adj[u] &= ~(1u << v);
                        else { adj[u] |= (1u << v); adj[v] &= ~(1u << u); }
                    } else if (move == 1) {
                        if (vu) adj[v] &= ~(1u << u);
                        else { adj[v] |= (1u << u); adj[u] &= ~(1u << v); }
                    } else {
                        if (uv) { adj[u] &= ~(1u << v); adj[v] |= (1u << u); }
                        else if (vu) { adj[v] &= ~(1u << u); adj[u] |= (1u << v); }
                        else adj[u] |= (1u << v);
                    }
                } else {
                    adj[u] ^= (1u << v);
                }
                if (!is_source_free(n, adj)) {
                    adj[u] = old_u; adj[v] = old_v;
                    continue;
                }
                double nv; int nmc, ncov;
                double nobj = eval_obj(adj, nv, nmc, ncov);
                double temp = 0.08 * pow(0.05, (double)s / steps);
                if (nobj <= cur_obj || ((rng() % 1000000) / 1000000.0 < exp((cur_obj - nobj) / temp))) {
                    cur_obj = nobj; cur_val = nv; cur_mc = nmc; cur_cov = ncov;
                    if (nv < best_val) {
                        best_val = nv; best_mc_sz = nmc; best_min_cov = ncov;
                        memcpy(best_adj, adj, sizeof(adj));
                        if (nv < 0.4999) {
                            print_graph(label, n, adj, nv, nmc, ncov);
                            return;
                        }
                    }
                } else {
                    adj[u] = old_u; adj[v] = old_v;
                }
            }
        }
        print_graph(label, n, best_adj, best_val, best_mc_sz, best_min_cov);
    };

    vector<uint32_t> G9 = {320, 192, 384, 65, 130, 260, 32, 8, 16};
    run_sa(11, false, 1, 30, 600, "G9+2_ori_uncov", &G9, 9);
    run_sa(12, false, 1, 30, 600, "G9+3_ori_uncov", &G9, 9);
    run_sa(11, true,  1, 30, 600, "G9+2_dig_uncov", &G9, 9);
    run_sa(12, true,  1, 30, 600, "G9+3_dig_uncov", &G9, 9);

    for (int n = 7; n <= 11; ++n) {
        string s1 = "gen_ori_m0_n" + to_string(n);
        string s2 = "gen_ori_m1_n" + to_string(n);
        string s3 = "gen_dig_m1_n" + to_string(n);
        run_sa(n, false, 0, 20, 600, s1.c_str());
        run_sa(n, false, 1, 20, 600, s2.c_str());
        run_sa(n, true,  1, 20, 600, s3.c_str());
    }
    return 0;
}
