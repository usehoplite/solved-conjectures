#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using namespace std;

static constexpr int INF = 1000000;

struct Params {
    int Delta;
    int e;          // 1 = even n, 0 = odd n
    bool oriented;  // true = no digons, false = arbitrary digons
    int sink_k_max; // 0 for sink-free / even-n; >0 for odd-n sink dichotomy
};

// Compute q_min(lc) = min_{di in [max(delta_min, lc), Delta]} max(0, S_min[di] - Delta * (di - lc))
int compute_qmin(int lc, int Delta, int delta_min, const vector<int>& S_min) {
    int lo = max(delta_min, lc);
    if (lo > Delta) return INF;
    int best = INF;
    for (int di = lo; di <= Delta; ++di) {
        if (S_min[di] >= INF / 2) continue;
        int val = max(0, S_min[di] - Delta * (di - lc));
        best = min(best, val);
    }
    return (best >= INF / 2) ? INF : best;
}

inline int compute_U_lb_submasks(int avail_mask, int d, int Delta, int m2,
                                 const int* c, const int* q, int sum_c_all) {
    int best = 0;
    for (int sub = avail_mask; sub > 0; sub = (sub - 1) & avail_mask) {
        int sum_q = 0, sum_c = 0, max_c = 0, sz = 0;
        int tmp = sub;
        while (tmp) {
            int i = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            sum_q += q[i];
            sum_c += c[i];
            if (c[i] > max_c) max_c = c[i];
            ++sz;
        }
        if (sum_q - 1 <= best) continue;
        int sum_c_out = sum_c_all - sum_c;
        int m2_min = max(max_c, (sum_c + sz - 1) / sz);
        int m2_from_out = m2 - (sum_c_out >> 1);
        if (m2_from_out > m2_min) m2_min = m2_from_out;
        int pen = Delta * (sum_c - m2_min);
        int val = sum_q - pen - 1;
        if (val > best) best = val;
    }
    return best;
}

int evaluate_tuple(int d, const Params& P, int delta_min, const vector<int>& g,
                   const int* l, const int* c, int m2, const int* q_table,
                   int S, int sum_c_all) {
    int g_cur = g[d];
    if (S < g_cur) return INF;

    int q[8];
    for (int i = 0; i < d; ++i) {
        q[i] = q_table[l[i] + c[i]];
        if (q[i] >= INF / 2) return INF;
        if (q[i] - 1 > S - g_cur) return INF;
    }

    int full_mask = (1 << d) - 1;
    int U_lb_all = compute_U_lb_submasks(full_mask, d, P.Delta, m2, c, q, sum_c_all);
    int g_max_allowed = S - U_lb_all;
    if (g_max_allowed < g_cur) return INF;

    int U_lb_cache[128];
    for (int m = 0; m <= full_mask; ++m) U_lb_cache[m] = -1;
    U_lb_cache[full_mask] = U_lb_all;
    U_lb_cache[0] = 0;
    auto get_U_lb = [&](int mask) -> int {
        if (U_lb_cache[mask] < 0) {
            U_lb_cache[mask] = compute_U_lb_submasks(mask, d, P.Delta, m2, c, q, sum_c_all);
        }
        return U_lb_cache[mask];
    };

    int i0_list[8];
    int n_i0 = 0;
    for (int i = 0; i < d; ++i) {
        if (l[i] >= 1) {
            if (i == 0 || l[i] != l[i - 1] || c[i] != c[i - 1]) {
                i0_list[n_i0++] = i;
            }
        }
    }
    if (n_i0 == 0) {
        if (m2 >= 1) i0_list[n_i0++] = -1;
        else return INF;
    }

    auto eval_for_i0 = [&](int i0, int stop_at) -> int {
        int best_g = INF;
        for (int d1 = delta_min; d1 <= P.Delta; ++d1) {
            if (g[d1] >= INF / 2) continue;
            int base_const = d + g[d1] + 2 + P.e;
            for (int stov = 0; stov <= 1; ++stov) {
                int max_h = d1 - stov;
                if (max_h < 0) continue;
                for (int hmask = 0; hmask <= full_mask; ++hmask) {
                    int h = __builtin_popcount(hmask);
                    if (h > max_h) continue;
                    if (P.oriented) {
                        if (i0 >= 0 && (hmask & (1 << i0))) continue;
                        if (i0 < 0 && h > d - 2) continue;
                    }
                    int w_in = stov + h;
                    int w_out = d1 - w_in;
                    if (w_out > S - g_cur) continue;

                    int sum_l_hit = 0, sum_c_hit = 0;
                    int tmp = hmask;
                    while (tmp) {
                        int j = __builtin_ctz(tmp);
                        tmp &= tmp - 1;
                        sum_l_hit += l[j];
                        sum_c_hit += c[j];
                    }
                    int sum_c_miss = sum_c_all - sum_c_hit;
                    int self_in_hit = (i0 >= 0 && (hmask & (1 << i0))) ? 1 : 0;
                    int m2_self = (i0 < 0) ? 1 : 0;
                    int m2_forced = max(0, m2 - m2_self - sum_c_miss);
                    int m2_max = (h <= 1) ? 0 : min(m2 - m2_self, sum_c_hit >> 1);
                    int sb_min = sum_l_hit - self_in_hit + m2_forced;
                    int sb_max = sum_l_hit - self_in_hit + m2_max;

                    int miss_mask = full_mask ^ hmask;
                    int U_lb_miss = get_U_lb(miss_mask);
                    int w_or_U = max(w_out, U_lb_miss);

                    int min_csv_delta = (stov == 1) ? -(d - h) : 0;
                    if (base_const + min_csv_delta + sb_min + w_or_U > S) continue;

                    int csv_outer = (stov == 1) ? miss_mask : 0;
                    int csv_mask = csv_outer;
                    while (true) {
                        int c_sv = __builtin_popcount(csv_mask);
                        int ub2_lb = 0;
                        if (c_sv > 0) {
                            int sum_l_csv = 0, sum_c_csv = 0, max_c_csv = 0;
                            bool s1_in_l_csv = false;
                            int t2 = csv_mask;
                            while (t2) {
                                int j = __builtin_ctz(t2);
                                t2 &= t2 - 1;
                                sum_l_csv += l[j];
                                sum_c_csv += c[j];
                                if (c[j] > max_c_csv) max_c_csv = c[j];
                                if (j == i0) s1_in_l_csv = true;
                            }
                            int sum_c_not_csv = sum_c_all - sum_c_csv;
                            int m2_csv_min = max(max_c_csv, (sum_c_csv + c_sv - 1) / c_sv);
                            m2_csv_min = max(m2_csv_min, m2 - (sum_c_not_csv >> 1));
                            int sub_s1 = (i0 >= 0) ? (s1_in_l_csv ? 1 : 0) : (m2_csv_min > 0 ? 1 : 0);
                            ub2_lb = sum_l_csv + m2_csv_min - sub_s1;
                        }

                        int rhs_no_b = base_const - c_sv + w_or_U + ub2_lb;
                        int b_upper = min(sb_max, S - rhs_no_b);
                        if (b_upper >= sb_min) {
                            int g_forced = (b_upper < d + g_cur + g[d1] + 2 * w_out + P.e - 2) ? (base_const - c_sv - b_upper + ub2_lb) : (base_const - c_sv - (P.Delta - 1) * b_upper + ub2_lb);
                            if (g_forced < g_cur) g_forced = g_cur;
                            if (g_forced <= g_max_allowed) {
                                if (g_forced < best_g) {
                                    best_g = g_forced;
                                    if (best_g <= stop_at) return best_g;
                                }
                            }
                        }

                        if (csv_mask == 0) break;
                        csv_mask = (csv_mask - 1) & csv_outer;
                    }
                }
            }
        }
        return best_g;
    };

    if (P.sink_k_max == 0) {
        int req_g = g_cur;
        for (int idx = 0; idx < n_i0; ++idx) {
            int g_i0 = eval_for_i0(i0_list[idx], req_g);
            if (g_i0 >= INF / 2) return INF;
            if (g_i0 > req_g) req_g = g_i0;
        }
        return (req_g <= g_max_allowed) ? req_g : INF;
    } else {
        int best_g = INF;
        for (int idx = 0; idx < n_i0; ++idx) {
            int g_i0 = eval_for_i0(i0_list[idx], g_cur);
            if (g_i0 < best_g) best_g = g_i0;
            if (best_g <= g_cur) return g_cur;
        }
        if (m2 >= 1 && i0_list[0] != -1) {
            int g_m2 = eval_for_i0(-1, g_cur);
            if (g_m2 < best_g) best_g = g_m2;
        }
        return (best_g <= g_max_allowed) ? best_g : INF;
    }
}

struct EvalResult {
    uint64_t raw_configs = 0;
    uint64_t survivors = 0;
    int new_g = INF;
    int new_S = INF;
};

EvalResult run_degree(int d, const Params& P, int delta_min,
                      const vector<int>& g, const vector<int>& S_min) {
    EvalResult res;
    int q_table[16];
    for (int lc = 0; lc <= P.Delta; ++lc) {
        q_table[lc] = compute_qmin(lc, P.Delta, delta_min, S_min);
    }

    vector<pair<int, int>> pairs;
    for (int l = P.Delta; l >= 0; --l) {
        for (int c = P.Delta - l; c >= 0; --c) {
            pairs.push_back({l, c});
        }
    }
    int np = (int)pairs.size();
    int l_arr[8], c_arr[8];

    auto dfs = [&](auto&& self, int idx, int start_p, int sum_l, int sum_c, int max_c) -> void {
        if (idx == d) {
            int m2_lo = (sum_c == 0) ? 0 : max(max_c, (sum_c + d - 1) / d);
            int m2_hi = sum_c >> 1;
            for (int m2 = m2_lo; m2 <= m2_hi; ++m2) {
                if (m2 == 0 && sum_c > 0) continue;
                int S = sum_l + m2;
                if (S < S_min[d]) continue;
                res.raw_configs++;
                int gv = evaluate_tuple(d, P, delta_min, g, l_arr, c_arr, m2, q_table, S, sum_c);
                if (gv < INF / 2) { if (d == 3 && P.Delta == 7 && P.e == 0 && delta_min == 2 && gv == 5 && res.survivors < 5) { cout << "      SURV: l=("; for(int i=0;i<d;++i) cout<<l_arr[i]<<(i+1<d?",":""); cout<<") c=("; for(int i=0;i<d;++i) cout<<c_arr[i]<<(i+1<d?",":""); cout<<") m2="<<m2<<" S="<<S<<" gv="<<gv<<endl; }
                    res.survivors++;
                    if (gv < res.new_g) res.new_g = gv;
                    if (S < res.new_S) res.new_S = S;
                }
            }
            return;
        }
        for (int p = start_p; p < np; ++p) {
            l_arr[idx] = pairs[p].first;
            c_arr[idx] = pairs[p].second;
            self(self, idx + 1, p, sum_l + l_arr[idx], sum_c + c_arr[idx], max(max_c, c_arr[idx]));
        }
    };

    dfs(dfs, 0, 0, 0, 0, 0);
    return res;
}

void run_kleene(const string& name, const Params& P, int max_d_run) {
    cout << "=== " << name << " (Delta=" << P.Delta << ", e=" << P.e
         << ", ori=" << P.oriented << ") ===" << endl;
    vector<int> g(P.Delta + 1, INF);
    vector<int> S_min(P.Delta + 1, INF);
    for (int d = 1; d <= P.Delta; ++d) {
        g[d] = d + 2 + P.e;
        S_min[d] = g[d];
    }

    for (int iter = 1; iter <= 25; ++iter) {
        int delta_min = 1;
        while (delta_min <= P.Delta && g[delta_min] >= INF / 2) ++delta_min;
        if (delta_min > P.Delta) break;

        // Universal Theorem 1.1++ S_min floor: S_min[d] >= min_{d1 >= delta_min} (d1 + g[d1] + 1 + e)
        int s_univ = INF;
        for (int d1 = delta_min; d1 <= P.Delta; ++d1) {
            if (g[d1] < INF / 2) s_univ = min(s_univ, d1 + g[d1] + 1 + P.e);
        }
        for (int d = delta_min; d <= P.Delta; ++d) {
            if (g[d] < INF / 2) {
                S_min[d] = max(S_min[d], max(g[d], s_univ));
            }
        }

        vector<int> g_next = g;
        vector<int> S_next = S_min;
        bool changed = false;
        cout << "  Iter " << iter << " (delta_min=" << delta_min << ", g=[";
        for (int d = 1; d <= P.Delta; ++d) {
            if (d > 1) cout << ",";
            if (g[d] >= INF / 2) cout << "INF"; else cout << g[d];
        }
        cout << "], S_min=[";
        for (int d = 1; d <= P.Delta; ++d) {
            if (d > 1) cout << ",";
            if (S_min[d] >= INF / 2) cout << "INF"; else cout << S_min[d];
        }
        cout << "]):" << endl;

        for (int d = delta_min; d <= max_d_run; ++d) {
            if (g[d] >= INF / 2) continue;
            auto t0 = chrono::steady_clock::now();
            EvalResult r = run_degree(d, P, delta_min, g, S_min);
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "    d=" << d << ": raw=" << r.raw_configs
                 << ", surv=" << r.survivors
                 << ", new_g=" << (r.new_g >= INF / 2 ? -1 : r.new_g)
                 << ", new_S=" << (r.new_S >= INF / 2 ? -1 : r.new_S)
                 << " (" << dt << "s)" << endl;
            if (r.new_g > g_next[d]) {
                g_next[d] = r.new_g;
                changed = true;
            }
            if (r.new_S > S_next[d]) {
                S_next[d] = r.new_S;
                changed = true;
            }
        }
        g = g_next;
        S_min = S_next;
        if (!changed) {
            cout << "  CONVERGED!" << endl;
            break;
        }
    }
    cout << endl;
}

int main(int argc, char** argv) {
    int mode = (argc > 1) ? stoi(argv[1]) : 0;
    if (mode == 0 || mode == 1) run_kleene("Even-Order General Delta<=6 (Thm 3.G)", {6, 1, false, 0}, 6);
    if (mode == 0 || mode == 2) run_kleene("Odd-Order SF General Delta<=6 (Thm 2.G)", {6, 0, false, 0}, 6);
    if (mode == 0 || mode == 3) run_kleene("Even-Order Oriented Delta<=7 (Thm 2.1, d<=6)", {7, 1, true, 0}, 6);
    if (mode == 0 || mode == 4) run_kleene("Even-Order General Delta<=7 (Thm 2.2, d<=5)", {7, 1, false, 0}, 5);
    if (mode == 0 || mode == 5) run_kleene("Odd-Order SF Oriented Delta<=7 (Thm 3.2, d<=4)", {7, 0, true, 0}, 4);
    return 0;
}
