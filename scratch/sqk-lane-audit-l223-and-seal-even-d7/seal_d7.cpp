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
                                 const int* c, const int* q, int sum_c_all, int q_pos_mask) {
    int active = avail_mask & q_pos_mask;
    if (active == 0) return 0;
    int best = 0;
    for (int sub = active; sub > 0; sub = (sub - 1) & active) {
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
    int q_pos_mask = 0;
    for (int i = 0; i < d; ++i) {
        q[i] = q_table[l[i] + c[i]];
        if (q[i] >= INF / 2) return INF;
        if (q[i] - 1 > S - g_cur) return INF;
        if (q[i] > 0) q_pos_mask |= (1 << i);
    }

    int full_mask = (1 << d) - 1;
    int U_lb_all = compute_U_lb_submasks(full_mask, d, P.Delta, m2, c, q, sum_c_all, q_pos_mask);
    int g_max_allowed = S - U_lb_all;
    if (g_max_allowed < g_cur) return INF;
    if (stop_if_le >= 0 && g_cur > stop_if_le) return g_cur;

    int U_lb_cache[128];
    for (int m = 0; m <= full_mask; ++m) U_lb_cache[m] = -1;
    U_lb_cache[full_mask] = U_lb_all;
    U_lb_cache[0] = 0;
    auto get_U_lb = [&](int mask) -> int {
        int key = mask & q_pos_mask;
        if (U_lb_cache[key] < 0) {
            U_lb_cache[key] = compute_U_lb_submasks(key, d, P.Delta, m2, c, q, sum_c_all, q_pos_mask);
        }
        return U_lb_cache[key];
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

    int d1_order[8];
    int n_d1 = 0;
    for (int d1 = delta_min; d1 <= P.Delta; ++d1) {
        if (g[d1] < INF / 2) d1_order[n_d1++] = d1;
    }
    sort(d1_order, d1_order + n_d1, [&](int a, int b) { return g[a] < g[b]; });

    int zero_lc_mask = 0;
    int zero_l_pos_c_mask = 0;
    for (int i = 0; i < d; ++i) {
        if (l[i] == 0 && c[i] == 0) zero_lc_mask |= (1 << i);
        else if (l[i] == 0 && c[i] > 0) zero_l_pos_c_mask |= (1 << i);
    }

    auto eval_for_i0 = [&](int i0, int stop_at) -> int {
        int best_g = INF;
        int opt_i0_mask = (i0 >= 0 && l[i0] == 1) ? (1 << i0) : 0;
        for (int di_idx = 0; di_idx < n_d1; ++di_idx) {
            int d1 = d1_order[di_idx];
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
                    int forced_csv = (stov == 1) ? (miss_mask & zero_lc_mask) : 0;
                    int branch_csv = (stov == 1) ? (miss_mask & (zero_l_pos_c_mask | opt_i0_mask)) : 0;
                    int min_csv_delta = -__builtin_popcount(forced_csv | branch_csv);
                    if (base_const + min_csv_delta + sb_min + w_out > S) continue;

                    int U_lb_miss = get_U_lb(miss_mask);
                    int w_or_U = max(w_out, U_lb_miss);
                    if (base_const + min_csv_delta + sb_min + w_or_U > S) continue;

                    int sub_mask = branch_csv;
                    while (true) {
                        int csv_mask = forced_csv | sub_mask;
                        int c_sv = __builtin_popcount(csv_mask);
                        int ub2_lb = 0;
                        if (c_sv > 0) {
                            int sum_l_csv = 0, sum_c_csv = 0, max_c_csv = 0;
                            bool s1_in_l_csv = false;
                            int t2 = sub_mask;
                            while (t2) {
                                int j = __builtin_ctz(t2);
                                t2 &= t2 - 1;
                                sum_l_csv += l[j];
                                sum_c_csv += c[j];
                                if (c[j] > max_c_csv) max_c_csv = c[j];
                                if (j == i0) s1_in_l_csv = true;
                            }
                            if (sum_c_csv > 0 || sum_l_csv > 0) {
                                int sum_c_not_csv = sum_c_all - sum_c_csv;
                                int c_sv_pos = __builtin_popcount(sub_mask);
                                int m2_csv_min = (sum_c_csv == 0) ? 0 : max(max_c_csv, (sum_c_csv + c_sv_pos - 1) / c_sv_pos);
                                m2_csv_min = max(m2_csv_min, m2 - (sum_c_not_csv >> 1));
                                int sub_s1 = (i0 >= 0) ? (s1_in_l_csv ? 1 : 0) : (m2_csv_min > 0 ? 1 : 0);
                                ub2_lb = sum_l_csv + m2_csv_min - sub_s1;
                            }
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

                        if (sub_mask == 0) break;
                        sub_mask = (sub_mask - 1) & branch_csv;
                    }
                }
            }
        }
        return best_g;
    };

    if (P.sink_k_max == 0) {
        int req_g = g_cur;
        for (int idx = 0; idx < n_i0; ++idx) {
            int stop_at = (stop_if_le >= 0) ? max(req_g, stop_if_le) : req_g;
            int g_i0 = eval_for_i0(i0_list[idx], stop_at);
            if (g_i0 >= INF / 2) return INF;
            if (g_i0 > req_g) req_g = g_i0;
            if (stop_if_le >= 0 && req_g > stop_if_le) return req_g;
        }
        return (req_g <= g_max_allowed) ? req_g : INF;
    } else {
        // Single-non-sink-s1 dichotomy: AT LEAST ONE non-sink s1 in S_init(v) exists
        // (either in some L_i with l_i >= 1, or in S_>=2 if m2 >= 1)
        int best_g = INF;
        int stop_at = (stop_if_le >= 0) ? max(g_cur, stop_if_le) : g_cur;
        for (int idx = 0; idx < n_i0; ++idx) {
            int g_i0 = eval_for_i0(i0_list[idx], stop_at);
            if (g_i0 < best_g) best_g = g_i0;
            if (best_g <= stop_at) return best_g;
        }
        if (m2 >= 1 && i0_list[0] != -1) {
            int g_m2 = eval_for_i0(-1, stop_at);
            if (g_m2 < best_g) best_g = g_m2;
        }
        return (best_g <= g_max_allowed) ? best_g : INF;
    }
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
                          int g_target = -1, bool print_surv = false, int S_cap = INF) {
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

    auto dfs = [&](auto&& self, int idx, int start_p, int sum_l, int sum_c, int max_c, int sum_q_c0, int max_q) -> void {
        int rem = d - idx;
        int max_2S = 2 * sum_l + sum_c + rem * max_2l_c_suffix[start_p];
        int S_max = max_2S >> 1;
        if (S_max < S_floor) {
            res.pruned_nodes++;
            return;
        }
        int U_lb_partial = max(sum_q_c0, max_q) - 1;
        if (U_lb_partial > S_max - g_cur) {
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
                if (S > S_cap) continue;
                if (U_lb_partial > S - g_cur) continue;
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
            if (sum_l + lp > S_cap) continue;
            l_arr[idx] = lp;
            c_arr[idx] = cp;
            int add_q = (cp == 0) ? q_table[lp] : 0;
            int qp = q_table[lp + cp];
            self(self, idx + 1, p, sum_l + lp, sum_c + cp, max(max_c, cp), sum_q_c0 + add_q, max(max_q, qp));
        }
    };

    dfs(dfs, 0, 0, 0, 0, 0, 0, 0);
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

void run_full_d7(const string& label, Params P, int phase1_max_d = 5, int phase2_max_d = 6, int phase3_max_d = 7) {
    vector<int> g(8, INF), S_min(8, INF);
    for (int d = 1; d <= 7; ++d) { g[d] = d + 2 + P.e; S_min[d] = g[d]; }

    cout << "=== " << label << " | PHASE 1 (d=1.." << phase1_max_d << ") ===" << endl;
    for (int iter = 1; iter <= 15; ++iter) {
        int delta_min = 1;
        while (delta_min <= 7 && g[delta_min] >= INF / 2) ++delta_min;
        if (delta_min > 7) { cout << "  ALL DEGREES CLOSED!" << endl; return; }
        update_univ_Smin(P, delta_min, g, S_min);
        vector<int> g_next = g, S_next = S_min;
        bool changed = false;
        cout << "  Iter " << iter << " delta_min=" << delta_min << " g=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
        cout << "] S_min=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
        cout << "]" << endl;
        for (int d = delta_min; d <= phase1_max_d; ++d) {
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

    cout << "\n=== " << label << " | PHASE 2 (d<= " << phase2_max_d << ") ===" << endl;
    for (int iter = 1; iter <= 15; ++iter) {
        int delta_min = 1;
        while (delta_min <= 7 && g[delta_min] >= INF / 2) ++delta_min;
        if (delta_min > 7) { cout << "  ALL DEGREES CLOSED!" << endl; return; }
        update_univ_Smin(P, delta_min, g, S_min);
        vector<int> g_next = g, S_next = S_min;
        bool changed = false;
        cout << "  Iter " << iter << " delta_min=" << delta_min << " g=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
        cout << "] S_min=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
        cout << "]" << endl;
        for (int d = delta_min; d <= phase2_max_d; ++d) {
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

    if (phase3_max_d <= phase2_max_d) return;
    cout << "\n=== " << label << " | PHASE 3 (d<=" << phase3_max_d << ") ===" << endl;
    for (int iter = 1; iter <= 15; ++iter) {
        int delta_min = 1;
        while (delta_min <= 7 && g[delta_min] >= INF / 2) ++delta_min;
        if (delta_min > 7) {
            cout << "  ALL DEGREES CLOSED TO 0! 100% SEALED!" << endl;
            break;
        }
        update_univ_Smin(P, delta_min, g, S_min);
        vector<int> g_next = g, S_next = S_min;
        bool changed = false;
        cout << "  Iter " << iter << " delta_min=" << delta_min << " g=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
        cout << "] S_min=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
        cout << "]" << endl;
        for (int d = delta_min; d <= phase3_max_d; ++d) {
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
        if (!changed) {
            cout << "  CONVERGED!" << endl;
            break;
        }
    }
}

void run_odd_gen_d6_sinks() {
    Params P{6, 0, false, 4};
    vector<int> g(7, INF), S_min(7, INF);
    for (int d = 1; d <= 6; ++d) { g[d] = d + 2 + P.e; S_min[d] = g[d]; }
    cout << "=== Odd-Order General Delta<=6 Single-Non-Sink-s1 Dichotomy (Simultaneous g(1..6)) ===" << endl;
    for (int phase_max_d : {4, 5, 6}) {
        cout << "  --- Phase max_d=" << phase_max_d << " ---" << endl;
        for (int iter = 1; iter <= 20; ++iter) {
            int delta_min = 1;
            while (delta_min <= 6 && g[delta_min] >= INF / 2) ++delta_min;
            if (delta_min > 6) {
                cout << "  ALL DEGREES d_min=1..6 CLOSED TO 0! 100% SEALED!" << endl;
                return;
            }
            update_univ_Smin(P, delta_min, g, S_min);
            vector<int> g_next = g, S_next = S_min;
            bool changed = false;
            cout << "  Iter " << iter << " delta_min=" << delta_min << " g=[";
            for (int d = 1; d <= 6; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
            cout << "] S_min=[";
            for (int d = 1; d <= 6; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
            cout << "]" << endl;
            for (int d = delta_min; d <= phase_max_d; ++d) {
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
    }
}

void run_odd_sf_ori_d7() {
    Params P{7, 0, true, 0};
    vector<int> g(8, INF), S_min(8, INF);
    for (int d = 1; d <= 7; ++d) { g[d] = d + 2 + P.e; S_min[d] = g[d]; }
    cout << "=== Odd-Order SF Oriented Delta<=7 (with exact S_min cap lifting) ===" << endl;
    for (int iter = 1; iter <= 20; ++iter) {
        int delta_min = 1;
        while (delta_min <= 7 && g[delta_min] >= INF / 2) ++delta_min;
        if (delta_min > 7) { cout << "  ALL DEGREES CLOSED!" << endl; return; }
        update_univ_Smin(P, delta_min, g, S_min);
        int cur_max_d = (delta_min >= 6) ? 7 : ((delta_min >= 5) ? 6 : 5);
        // Exact S_min lift for high degrees > cur_max_d via bounded S_cap (100% sound!)
        for (int d = cur_max_d + 1; d <= 7; ++d) {
            if (g[d] >= INF / 2) continue;
            int tries = 0;
            while (tries < 3 && S_min[d] <= 18) {
                EvalResult r = run_degree_bnb(d, P, delta_min, g, S_min, -1, false, S_min[d]);
                if (r.survivors == 0 && S_min[d] < 7 * d) {
                    S_min[d]++;
                    tries++;
                } else {
                    break;
                }
            }
        }
        vector<int> g_next = g, S_next = S_min;
        bool changed = false;
        cout << "  Iter " << iter << " delta_min=" << delta_min << " g=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
        cout << "] S_min=[";
        for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
        cout << "]" << endl;
        for (int d = delta_min; d <= cur_max_d; ++d) {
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
        if (!changed) {
            if (cur_max_d < 7) {
                cout << "  --- Entering d=7 phase ---" << endl;
                for (int it2 = 1; it2 <= 10; ++it2) {
                    int dmin2 = 1;
                    while (dmin2 <= 7 && g[dmin2] >= INF / 2) ++dmin2;
                    if (dmin2 > 7) { cout << "  ALL DEGREES CLOSED TO 0! 100% SEALED!" << endl; return; }
                    update_univ_Smin(P, dmin2, g, S_min);
                    vector<int> gn = g, Sn = S_min;
                    bool ch2 = false;
                    cout << "  D7-Iter " << it2 << " delta_min=" << dmin2 << " g=[";
                    for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (g[d]>=INF/2?-1:g[d]);
                    cout << "] S_min=[";
                    for (int d = 1; d <= 7; ++d) cout << (d>1?",":"") << (S_min[d]>=INF/2?-1:S_min[d]);
                    cout << "]" << endl;
                    for (int d = dmin2; d <= 7; ++d) {
                        if (g[d] >= INF / 2) continue;
                        auto t0 = chrono::steady_clock::now();
                        if (d == 7 && ch2) continue; // let d=5,6 converge before running d=7!
                        int gt = (d == 7 && dmin2 < 6) ? g[7] : -1;
                        EvalResult r = run_degree_bnb(d, P, dmin2, g, S_min, gt, false);
                        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                        cout << "    d=" << d << ": raw=" << r.raw_configs << " pruned=" << r.pruned_nodes
                             << " surv=" << r.survivors << " new_g=" << (r.new_g>=INF/2?-1:r.new_g)
                             << " new_S=" << (r.new_S>=INF/2?-1:r.new_S) << " (" << dt << "s)" << endl;
                        if (gt >= 0) {
                            if (r.survivors == 0) { gn[d] = max(gn[d], gt + 1); ch2 = true; }
                        } else {
                            if (r.new_g > gn[d]) { gn[d] = r.new_g; ch2 = true; }
                            if (r.new_S > Sn[d]) { Sn[d] = r.new_S; ch2 = true; }
                        }
                    }
                    g = gn; S_min = Sn;
                    if (!ch2) { cout << "  CONVERGED (d<=7)!" << endl; return; }
                }
            }
            break;
        }
    }
}

int evaluate_tuple_unpruned(int d, const Params& P, int delta_min, const vector<int>& g,
                            const int* l, const int* c, int m2, const int* q_table,
                            int S, int sum_c_all) {
    int g_cur = g[d];
    if (S < g_cur) return INF;
    int q[8];
    for (int i = 0; i < d; ++i) {
        q[i] = q_table[l[i] + c[i]];
        if (q[i] >= INF / 2) return INF;
    }
    int full_mask = (1 << d) - 1;
    auto get_U_lb = [&](int avail_mask) -> int {
        int best = 0;
        for (int sub = avail_mask; sub > 0; sub = (sub - 1) & avail_mask) {
            int sum_q = 0, sum_c = 0, max_c = 0, sz = 0;
            for (int i = 0; i < d; ++i) {
                if (sub & (1 << i)) {
                    sum_q += q[i]; sum_c += c[i];
                    max_c = max(max_c, c[i]); ++sz;
                }
            }
            int sum_c_out = sum_c_all - sum_c;
            int m2_min = max({max_c, (sum_c + sz - 1) / sz, m2 - (sum_c_out >> 1)});
            int val = sum_q - P.Delta * (sum_c - m2_min) - 1;
            best = max(best, val);
        }
        return best;
    };
    int U_lb_all = get_U_lb(full_mask);
    int g_max_allowed = S - U_lb_all;
    if (g_max_allowed < g_cur) return INF;

    vector<int> i0_list;
    for (int i = 0; i < d; ++i) if (l[i] >= 1) i0_list.push_back(i);
    if (i0_list.empty()) {
        if (m2 >= 1) i0_list.push_back(-1);
        else return INF;
    }
    auto eval_i0 = [&](int i0) -> int {
        int best_g = INF;
        for (int d1 = delta_min; d1 <= P.Delta; ++d1) {
            if (g[d1] >= INF / 2) continue;
            int base_const = d + g[d1] + 2 + P.e;
            for (int stov = 0; stov <= 1; ++stov) {
                for (int hmask = 0; hmask <= full_mask; ++hmask) {
                    int h = __builtin_popcount(hmask);
                    if (stov + h > d1) continue;
                    if (P.oriented) {
                        if (i0 >= 0 && (hmask & (1 << i0))) continue;
                        if (i0 < 0 && h > d - 2) continue;
                    }
                    int w_out = d1 - (stov + h);
                    if (w_out > S - g_cur) continue;
                    int sum_l_hit = 0, sum_c_hit = 0;
                    for (int j = 0; j < d; ++j) if (hmask & (1 << j)) { sum_l_hit += l[j]; sum_c_hit += c[j]; }
                    int self_in_hit = (i0 >= 0 && (hmask & (1 << i0))) ? 1 : 0;
                    int m2_self = (i0 < 0) ? 1 : 0;
                    int m2_forced = max(0, m2 - m2_self - (sum_c_all - sum_c_hit));
                    int m2_max = (h <= 1) ? 0 : min(m2 - m2_self, sum_c_hit >> 1);
                    int sb_min = sum_l_hit - self_in_hit + m2_forced;
                    int sb_max = sum_l_hit - self_in_hit + m2_max;
                    int miss_mask = full_mask ^ hmask;
                    int w_or_U = max(w_out, get_U_lb(miss_mask));
                    int csv_outer = (stov == 1) ? miss_mask : 0;
                    int csv_mask = csv_outer;
                    while (true) {
                        int c_sv = __builtin_popcount(csv_mask);
                        int ub2_lb = 0;
                        if (c_sv > 0) {
                            int sl = 0, sc = 0, mc = 0; bool inl = false;
                            for (int j = 0; j < d; ++j) if (csv_mask & (1 << j)) {
                                sl += l[j]; sc += c[j]; mc = max(mc, c[j]);
                                if (j == i0) inl = true;
                            }
                            int m2_csv = max({mc, (sc + c_sv - 1) / c_sv, m2 - ((sum_c_all - sc) >> 1)});
                            int sub_s1 = (i0 >= 0) ? (inl ? 1 : 0) : (m2_csv > 0 ? 1 : 0);
                            ub2_lb = sl + m2_csv - sub_s1;
                        }
                        int rhs_no_b = base_const - c_sv + w_or_U + ub2_lb;
                        int b_upper = min(sb_max, S - rhs_no_b);
                        if (b_upper >= sb_min) {
                            int g_forced = (b_upper < d + g_cur + g[d1] + 2 * w_out + P.e - 2)
                                ? (base_const - c_sv - b_upper + ub2_lb)
                                : (base_const - c_sv - (P.Delta - 1) * b_upper + ub2_lb);
                            if (g_forced < g_cur) g_forced = g_cur;
                            if (g_forced <= g_max_allowed) best_g = min(best_g, g_forced);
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
        for (int i0 : i0_list) {
            int gi = eval_i0(i0);
            if (gi >= INF / 2) return INF;
            req_g = max(req_g, gi);
        }
        return (req_g <= g_max_allowed) ? req_g : INF;
    } else {
        int best_g = INF;
        for (int i0 : i0_list) best_g = min(best_g, eval_i0(i0));
        if (m2 >= 1 && i0_list[0] != -1) best_g = min(best_g, eval_i0(-1));
        return (best_g <= g_max_allowed) ? best_g : INF;
    }
}

void run_diff_soundness_test() {
    cout << "=== PRUNING SOUNDNESS DIFFERENTIAL TEST (Unpruned Brute Force vs Fast BnB) ===" << endl;
    struct Case { string name; Params P; int d; int delta_min; vector<int> g; vector<int> S_min; };
    vector<Case> cases = {
        {"Even Ori D<=7 d=3 dmin=2", {7,1,true,0}, 3, 2, {INF,INF,9,6,7,8,9,10}, {INF,INF,11,11,11,11,11,11}},
        {"Even Gen D<=7 d=3 dmin=2", {7,1,false,0}, 3, 2, {INF,INF,9,6,7,8,9,10}, {INF,INF,11,11,11,11,11,11}},
        {"Even Ori D<=7 d=4 dmin=3", {7,1,true,0}, 4, 3, {INF,INF,INF,12,7,8,9,10}, {INF,INF,INF,14,14,14,13,13}},
        {"Even Gen D<=7 d=4 dmin=4", {7,1,false,0}, 4, 4, {INF,INF,INF,INF,10,8,9,10}, {INF,INF,INF,INF,17,17,15,15}},
        {"Odd SF Ori D<=7 d=4 dmin=3", {7,0,true,0}, 4, 3, {INF,INF,INF,11,7,7,8,9}, {INF,INF,INF,14,14,14,15,15}},
        {"Odd Gen Sink D<=6 d=4 dmin=3", {6,0,false,4}, 4, 3, {INF,INF,INF,10,6,7,8}, {INF,INF,INF,12,12,11,11}},
    };
    for (const auto& tc : cases) {
        EvalResult fast = run_degree_bnb(tc.d, tc.P, tc.delta_min, tc.g, tc.S_min, -1, false);
        int q_table[16];
        for (int lc = 0; lc <= tc.P.Delta; ++lc) q_table[lc] = compute_qmin(lc, tc.P.Delta, tc.delta_min, tc.S_min);
        vector<pair<int,int>> pairs;
        for (int l = tc.P.Delta; l >= 0; --l) for (int c = tc.P.Delta - l; c >= 0; --c) pairs.push_back({l, c});
        int l_arr[8], c_arr[8];
        uint64_t brute_surv = 0; int brute_g = INF, brute_S = INF;
        auto dfs = [&](auto&& self, int idx, int sp, int sl, int sc, int mc) -> void {
            if (idx == tc.d) {
                int m2_lo = (sc == 0) ? 0 : max(mc, (sc + tc.d - 1) / tc.d);
                int m2_hi = sc >> 1;
                for (int m2 = m2_lo; m2 <= m2_hi; ++m2) {
                    if (m2 == 0 && sc > 0) continue;
                    int S = sl + m2;
                    if (S < max(tc.S_min[tc.d], tc.g[tc.d])) continue;
                    int gv = evaluate_tuple_unpruned(tc.d, tc.P, tc.delta_min, tc.g, l_arr, c_arr, m2, q_table, S, sc);
                    if (gv < INF / 2) {
                        brute_surv++;
                        brute_g = min(brute_g, gv);
                        brute_S = min(brute_S, S);
                    }
                }
                return;
            }
            for (int p = sp; p < (int)pairs.size(); ++p) {
                l_arr[idx] = pairs[p].first; c_arr[idx] = pairs[p].second;
                self(self, idx + 1, p, sl + l_arr[idx], sc + c_arr[idx], max(mc, c_arr[idx]));
            }
        };
        dfs(dfs, 0, 0, 0, 0, 0);
        bool ok = (fast.survivors == brute_surv && fast.new_g == brute_g && fast.new_S == brute_S);
        cout << "  " << tc.name << ": fast=(surv=" << fast.survivors << ", g=" << (fast.new_g>=INF/2?-1:fast.new_g)
             << ", S=" << (fast.new_S>=INF/2?-1:fast.new_S) << ") brute=(surv=" << brute_surv
             << ", g=" << (brute_g>=INF/2?-1:brute_g) << ", S=" << (brute_S>=INF/2?-1:brute_S)
             << ") -> " << (ok ? "EXACT MATCH" : "MISMATCH!") << endl;
        assert(ok);
    }
    cout << "ALL 6 DIFFERENTIAL PRUNING SOUNDNESS CHECKS PASSED!" << endl;
}

void run_d6_general(const string& label, int e) {
    Params P{6, e, false, 0};
    vector<int> g(7, INF), S_min(7, INF);
    for (int d = 1; d <= 6; ++d) { g[d] = d + 2 + e; S_min[d] = g[d]; }
    cout << "=== " << label << " ===" << endl;
    for (int phase_max_d : {4, 5, 6}) {
        for (int iter = 1; iter <= 15; ++iter) {
            int delta_min = 1;
            while (delta_min <= 6 && g[delta_min] >= INF / 2) ++delta_min;
            if (delta_min > 6) { cout << "  ALL DEGREES d=1..6 CLOSED TO 0! 100% SEALED!" << endl; return; }
            update_univ_Smin(P, delta_min, g, S_min);
            vector<int> gn = g, Sn = S_min; bool ch = false;
            for (int d = delta_min; d <= phase_max_d; ++d) {
                if (g[d] >= INF / 2) continue;
                EvalResult r = run_degree_bnb(d, P, delta_min, g, S_min, -1, false);
                if (r.new_g > gn[d]) { gn[d] = r.new_g; ch = true; }
                if (r.new_S > Sn[d]) { Sn[d] = r.new_S; ch = true; }
            }
            g = gn; S_min = Sn;
            if (!ch) break;
        }
    }
}

int main(int argc, char** argv) {
    int mode = (argc > 1) ? stoi(argv[1]) : 1;
    if (mode == 1) run_full_d7("Even-Order Oriented Delta<=7", {7, 1, true, 0}, 5, 6, 7);
    if (mode == 2) run_full_d7("Even-Order General Delta<=7 (ARBITRARY DIGONS)", {7, 1, false, 0}, 5, 6, 7);
    if (mode == 3) run_odd_sf_ori_d7();
    if (mode == 4) run_odd_gen_d6_sinks();
    if (mode == 5) run_diff_soundness_test();
    if (mode == 6) run_d6_general("Even-Order General Delta<=6 (Thm 3.G)", 1);
    if (mode == 7) run_d6_general("Odd-Order SF General Delta<=6 (Thm 2.G)", 0);
    return 0;
}
