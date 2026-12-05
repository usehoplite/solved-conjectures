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
                   int S, int sum_c_all, int stop_if_le = -1) {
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
                            int g_forced = (b_upper < d + g_cur + g[d1] + 2 * w_out + P.e - 2)
                                ? (base_const - c_sv - b_upper + ub2_lb)
                                : (base_const - c_sv - (P.Delta - 1) * b_upper + ub2_lb);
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

    int req_g = g_cur;
    for (int idx = 0; idx < n_i0; ++idx) {
        int stop_at = (stop_if_le >= 0) ? max(req_g, stop_if_le) : req_g;
        int g_i0 = eval_for_i0(i0_list[idx], stop_at);
        if (g_i0 >= INF / 2) return INF;
        if (g_i0 > req_g) req_g = g_i0;
        if (stop_if_le >= 0 && req_g > stop_if_le) return req_g;
    }
    return (req_g <= g_max_allowed) ? req_g : INF;
}

struct EvalResult {
    uint64_t raw_configs = 0;
    uint64_t pruned_nodes = 0;
    uint64_t survivors = 0;
    int new_g = INF;
    int new_S = INF;
};

EvalResult run_degree_bnb(int d, const Params& P, int delta_min,
                          const vector<int>& g, const vector<int>& S_min,
                          int g_target = -1, bool print_surv = false) {
    EvalResult res;
    int q_table[16];
    for (int lc = 0; lc <= P.Delta; ++lc) {
        q_table[lc] = compute_qmin(lc, P.Delta, delta_min, S_min);
    }

    vector<pair<int, int>> pairs;
    for (int l = P.Delta; l >= 0; --l) {
        for (int c = P.Delta - l; c >= 0; --c) {
            if (q_table[l + c] < INF / 2) {
                pairs.push_back({l, c});
            }
        }
    }
    int np = (int)pairs.size();
    vector<int> max_2l_c_suffix(np + 1, 0);
    for (int p = np - 1; p >= 0; --p) {
        max_2l_c_suffix[p] = max(max_2l_c_suffix[p + 1], 2 * pairs[p].first + pairs[p].second);
    }

    int l_arr[8], c_arr[8];
    int S_floor = max(S_min[d], g[d]);
    int g_cur = g[d];

    auto dfs = [&](auto&& self, int idx, int start_p, int sum_l, int sum_c, int max_c, int sum_q_c0) -> void {
        int rem = d - idx;
        int max_2S = 2 * sum_l + sum_c + rem * max_2l_c_suffix[start_p];
        int S_max = max_2S >> 1;
        if (S_max < S_floor) {
            res.pruned_nodes++;
            return;
        }
        if (sum_q_c0 > 0 && sum_q_c0 - 1 > S_max - g_cur) {
            res.pruned_nodes++;
            return;
        }

        if (idx == d) {
            int m2_lo = (sum_c == 0) ? 0 : max(max_c, (sum_c + d - 1) / d);
            int m2_hi = sum_c >> 1;
            for (int m2 = m2_lo; m2 <= m2_hi; ++m2) {
                if (m2 == 0 && sum_c > 0) continue;
                int S = sum_l + m2;
                if (S < S_floor) continue;
                if (sum_q_c0 > 0 && sum_q_c0 - 1 > S - g_cur) continue;
                res.raw_configs++;
                int gv = evaluate_tuple(d, P, delta_min, g, l_arr, c_arr, m2, q_table, S, sum_c, g_target);
                if (gv < INF / 2) {
                    if (g_target >= 0 && gv <= g_target) {
                        res.survivors++;
                        if (gv < res.new_g) res.new_g = gv;
                        if (S < res.new_S) res.new_S = S;
                        if (print_surv && res.survivors <= 10) {
                            cout << "      WITNESS(g<=" << g_target << "): l=(";
                            for (int i = 0; i < d; ++i) cout << l_arr[i] << (i + 1 < d ? "," : "");
                            cout << ") c=(";
                            for (int i = 0; i < d; ++i) cout << c_arr[i] << (i + 1 < d ? "," : "");
                            cout << ") m2=" << m2 << " S=" << S << " gv=" << gv << endl;
                        }
                    } else if (g_target < 0) {
                        res.survivors++;
                        if (gv < res.new_g) res.new_g = gv;
                        if (S < res.new_S) res.new_S = S;
                        if (print_surv && res.survivors <= 10) {
                            cout << "      SURV: l=(";
                            for (int i = 0; i < d; ++i) cout << l_arr[i] << (i + 1 < d ? "," : "");
                            cout << ") c=(";
                            for (int i = 0; i < d; ++i) cout << c_arr[i] << (i + 1 < d ? "," : "");
                            cout << ") m2=" << m2 << " S=" << S << " gv=" << gv << endl;
                        }
                    }
                }
            }
            return;
        }
        for (int p = start_p; p < np; ++p) {
            int lp = pairs[p].first;
            int cp = pairs[p].second;
            l_arr[idx] = lp;
            c_arr[idx] = cp;
            int add_q = (cp == 0) ? q_table[lp] : 0;
            self(self, idx + 1, p, sum_l + lp, sum_c + cp, max(max_c, cp), sum_q_c0 + add_q);
        }
    };

    dfs(dfs, 0, 0, 0, 0, 0, 0);
    return res;
}

void update_univ_Smin(const Params& P, int delta_min, const vector<int>& g, vector<int>& S_min) {
    int s_univ = INF;
    for (int d1 = delta_min; d1 <= P.Delta; ++d1) {
        if (g[d1] < INF / 2) s_univ = min(s_univ, d1 + g[d1] + 1 + P.e);
    }
    for (int d = delta_min; d <= P.Delta; ++d) {
        if (g[d] < INF / 2) S_min[d] = max(S_min[d], max(g[d], s_univ));
    }
}

void run_even_ori_d7() {
    Params P{7, 1, true, 0};
    vector<int> g(8, INF), S_min(8, INF);
    for (int d = 1; d <= 7; ++d) { g[d] = d + 2 + P.e; S_min[d] = g[d]; }

    cout << "=== PHASE 1: Even-Order Oriented Delta<=7 (d=1..5) ===" << endl;
    for (int iter = 1; iter <= 15; ++iter) {
        int delta_min = 1;
        while (delta_min <= 7 && g[delta_min] >= INF / 2) ++delta_min;
        update_univ_Smin(P, delta_min, g, S_min);
        vector<int> g_next = g, S_next = S_min;
        bool changed = false;
        cout << "  Iter " << iter << " delta_min=" << delta_min << " g=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
        cout << "] S_min=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
        cout << "]" << endl;
        for (int d = delta_min; d <= 5; ++d) {
            if (g[d] >= INF / 2) continue;
            auto t0 = chrono::steady_clock::now();
            EvalResult r = run_degree_bnb(d, P, delta_min, g, S_min, -1, false);
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "    d=" << d << ": raw=" << r.raw_configs << " pruned=" << r.pruned_nodes
                 << " surv=" << r.survivors << " new_g=" << (r.new_g>=INF/2?-1:r.new_g)
                 << " new_S=" << (r.new_S>=INF/2?-1:r.new_S) << " (" << dt << "s)" << endl;
            if (r.new_g > g_next[d]) { g_next[d] = r.new_g; changed = true; }
            if (r.new_S > S_next[d]) { S_next[d] = r.new_S; changed = true; }
        }
        g = g_next; S_min = S_next;
        if (!changed) break;
    }

    cout << "\n=== PHASE 2: Couple d=5, 6 (delta_min=5) ===" << endl;
    for (int iter = 1; iter <= 15; ++iter) {
        int delta_min = 1;
        while (delta_min <= 7 && g[delta_min] >= INF / 2) ++delta_min;
        update_univ_Smin(P, delta_min, g, S_min);
        vector<int> g_next = g, S_next = S_min;
        bool changed = false;
        cout << "  Iter " << iter << " delta_min=" << delta_min << " g=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
        cout << "] S_min=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
        cout << "]" << endl;
        for (int d = delta_min; d <= 6; ++d) {
            if (g[d] >= INF / 2) continue;
            auto t0 = chrono::steady_clock::now();
            EvalResult r = run_degree_bnb(d, P, delta_min, g, S_min, -1, (d == 5 && iter >= 2));
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "    d=" << d << ": raw=" << r.raw_configs << " pruned=" << r.pruned_nodes
                 << " surv=" << r.survivors << " new_g=" << (r.new_g>=INF/2?-1:r.new_g)
                 << " new_S=" << (r.new_S>=INF/2?-1:r.new_S) << " (" << dt << "s)" << endl;
            if (r.new_g > g_next[d]) { g_next[d] = r.new_g; changed = true; }
            if (r.new_S > S_next[d]) { S_next[d] = r.new_S; changed = true; }
        }
        g = g_next; S_min = S_next;
        if (!changed) break;
    }

    cout << "\n=== PHASE 3: TEST d=7 TARGET g(7) >= 11 (check g<=10) ===" << endl;
    int delta_min = 1;
    while (delta_min <= 7 && g[delta_min] >= INF / 2) ++delta_min;
    update_univ_Smin(P, delta_min, g, S_min);
    cout << "  Entering d=7 with delta_min=" << delta_min << " g=[";
    for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
    cout << "] S_min=[";
    for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
    cout << "]" << endl;

    auto t0 = chrono::steady_clock::now();
    EvalResult r7 = run_degree_bnb(7, P, delta_min, g, S_min, 10, true);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  d=7 (check g<=10): raw=" << r7.raw_configs << " pruned=" << r7.pruned_nodes
         << " witnesses(g<=10)=" << r7.survivors << " (" << dt << "s)" << endl;
}

int main() {
    run_even_ori_d7();
    return 0;
}
