#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

using namespace std;

static constexpr int INF = 1000000;

struct TupleSample {
    int S, m2, pack_full, U_max, g_lb;
    vector<int> l, c;
};

struct DegreeResult {
    long long raw_configs = 0;
    long long survivors = 0;
    int new_g = INF;
    vector<TupleSample> samples;
};

static inline int min_M2_I(int d, const int* c, int m2, int mask) {
    int max_in = 0, sum_out = 0, max_out = 0;
    for (int i = 0; i < d; ++i) {
        if (mask & (1 << i)) {
            if (c[i] > max_in) max_in = c[i];
        } else {
            sum_out += c[i];
            if (c[i] > max_out) max_out = c[i];
        }
    }
    int max_outside = min(sum_out / 2, sum_out - max_out);
    return max(max_in, m2 - max_outside);
}

static int check_s1_min_g(
    int Delta, int e, bool oriented, int d,
    const int* l, const int* c, const int* rmax, const int* qmin,
    int m2, int S, int g_d, int U_max,
    const int* g_vec, int delta_min,
    const int* pack_lb, int max_pack_all, int j0
) {
    const int full_mask = (1 << d) - 1;
    int max_pack_excl = 0;
    if (j0 >= 0) {
        int excl = full_mask ^ (1 << j0);
        for (int m = excl; m > 0; m = (m - 1) & excl) {
            if (pack_lb[m] > max_pack_excl) max_pack_excl = pack_lb[m];
        }
    }
    int max_unew = (j0 >= 0) ? (U_max - max_pack_excl) : U_max;
    if (max_unew < 0) return INF;

    int best_g_lb = INF;
    for (int d1 = delta_min; d1 <= Delta; ++d1) {
        int g1 = g_vec[d1];
        if (g1 >= INF) continue;
        for (int c_sv = 0; c_sv <= 1; ++c_sv) {
            if (c_sv > d1) continue;
            int allowed_hit = (oriented && j0 >= 0) ? (full_mask ^ (1 << j0)) : full_mask;
            for (int hmask = allowed_hit; ; hmask = (hmask - 1) & allowed_hit) {
                int h = __builtin_popcount(hmask);
                if (c_sv + h <= d1) {
                    int u_new = d1 - c_sv - h;
                    if (u_new <= max_unew) {
                        int s_both_lb = 0;
                        int sum_c_hit = 0, max_c_hit = 0;
                        int sum_c_not_hit = 0;
                        int sum_r_hit = 0;
                        int u_s1_out_lb = 0;
                        for (int i = 0; i < d; ++i) {
                            if (hmask & (1 << i)) {
                                s_both_lb += l[i] - (i == j0 ? 1 : 0);
                                sum_c_hit += c[i];
                                if (c[i] > max_c_hit) max_c_hit = c[i];
                                sum_r_hit += rmax[i];
                                if (j0 >= 0) {
                                    int pen = Delta * c[i] + ((i == j0) ? u_new : 0);
                                    if (qmin[i] > pen) u_s1_out_lb += qmin[i] - pen;
                                }
                            } else {
                                sum_c_not_hit += c[i];
                            }
                        }
                        int m2_forced = max(0, m2 - sum_c_not_hit - (j0 == -1 ? 1 : 0));
                        int s_both_lb_total = s_both_lb + m2_forced;
                        int s_both_ub_struct = s_both_lb + min(m2, min(sum_c_hit / 2, sum_c_hit - max_c_hit));

                        // Zero-loss W_out / U_new Explosion lower bound on |U_safe(v, s1)| = |U(v) \ U(s1)|:
                        int w_out_mask = full_mask ^ hmask;
                        int max_pack_wout = 0;
                        for (int m = w_out_mask; m > 0; m = (m - 1) & w_out_mask) {
                            if (pack_lb[m] > max_pack_wout) max_pack_wout = pack_lb[m];
                        }
                        int max_pack_wout_excl = 0;
                        if (j0 >= 0) {
                            int w_out_excl = w_out_mask & ~(1 << j0);
                            for (int m = w_out_excl; m > 0; m = (m - 1) & w_out_excl) {
                                if (pack_lb[m] > max_pack_wout_excl) max_pack_wout_excl = pack_lb[m];
                            }
                        }
                        int u_safe_lb = max(max_pack_wout, (j0 >= 0) ? (max_pack_wout_excl + u_new) : u_new);

                        int allowed_in = (c_sv == 1) ? (full_mask ^ hmask) : 0;
                        for (int inmask = allowed_in; ; inmask = (inmask - 1) & allowed_in) {
                            int w_in = __builtin_popcount(inmask);
                            int u_b2_lb = 0;
                            if (inmask != 0) {
                                for (int j = 0; j < d; ++j) {
                                    if (inmask & (1 << j)) u_b2_lb += l[j];
                                }
                                u_b2_lb += min_M2_I(d, c, m2, inmask);
                                if (j0 >= 0 && (inmask & (1 << j0))) u_b2_lb -= 1;
                                else if (j0 == -1 && m2 > 0 && u_b2_lb > 0) u_b2_lb -= 1;
                                if (u_b2_lb < 0) u_b2_lb = 0;
                            }
                            // Coupled exact b = |S_both| from Boxed Theorem 1.1++:
                            // S - u_safe_lb >= d + 2 + e + g1 + b - w_in + u_b2_lb
                            int b_cap_11 = S - (d + u_safe_lb + g1 + 2 + e - w_in + u_b2_lb);
                            int b_max = min(s_both_ub_struct, b_cap_11);
                            if (b_max >= s_both_lb_total) {
                                // Cross-Bucket Lemma B (maximized at b = b_max):
                                int lhs_cb = w_in + b_max + sum_r_hit + Delta * u_new;
                                int rhs_cb = g1 + u_b2_lb + u_s1_out_lb;
                                if (lhs_cb >= rhs_cb) {
                                    // Inequality II (minimized at b = b_max):
                                    int g_sub1 = d + 2 + e + g1 - w_in - b_max + u_b2_lb + u_s1_out_lb;
                                    int g_cand = max(g_d, g_sub1);
                                    if (c_sv == 0 && b_max >= g_d + d + e + 2 * u_new - 2 + g1 + u_b2_lb + u_s1_out_lb) {
                                        int g_sub2 = d + e + g1 - b_max + u_b2_lb + u_s1_out_lb;
                                        g_cand = max(g_d, min(g_sub1, g_sub2));
                                    }
                                    int U_min_here = max(max_pack_all, (j0 >= 0) ? (max_pack_excl + u_new) : u_new);
                                    if (S - U_min_here >= g_cand) {
                                        if (g_cand < best_g_lb) {
                                            best_g_lb = g_cand;
                                            if (best_g_lb <= g_d) return g_d;
                                        }
                                    }
                                }
                            }
                            if (inmask == 0) break;
                        }
                    }
                }
                if (hmask == 0) break;
            }
        }
    }
    return best_g_lb;
}

static DegreeResult eval_degree(
    int Delta, int e, bool oriented, int d,
    const int* g_vec, int delta_min,
    int max_samples = 5,
    bool stop_on_no_lift = false
) {
    DegreeResult res;
    if (g_vec[d] >= INF) return res;
    int g_d = g_vec[d];
    const int full_mask = (1 << d) - 1;

    struct Pair { int l, c, rmax, qmin; };
    vector<Pair> pairs;
    for (int l = 0; l <= Delta; ++l) {
        for (int c = 0; l + c <= Delta; ++c) {
            int deg_lo = max(delta_min, l + c);
            int rmax = -1;
            int qmin = INF;
            for (int deg = deg_lo; deg <= Delta; ++deg) {
                if (g_vec[deg] >= INF) continue;
                int r = deg - (l + c);
                if (r > rmax) rmax = r;
                int q = g_vec[deg] - Delta * r - (r >= d - 1 ? 1 : 0);
                if (q < 0) q = 0;
                if (q < qmin) qmin = q;
            }
            if (rmax >= 0) {
                pairs.push_back({l, c, rmax, qmin});
            }
        }
    }
    sort(pairs.begin(), pairs.end(), [](const Pair& a, const Pair& b) {
        if (a.l != b.l) return a.l > b.l;
        return a.c > b.c;
    });

    // Safe lower bound on S:
    // By Theorem 3.B, S >= g_d.
    // Also by Inequality I with min_{d1} (d1 + g(d1)) - (1 + d):
    int min_d1_g1 = INF;
    for (int d1 = delta_min; d1 <= Delta; ++d1) {
        if (g_vec[d1] < INF && d1 + g_vec[d1] < min_d1_g1) {
            min_d1_g1 = d1 + g_vec[d1];
        }
    }
    int S_min = max(g_d, (min_d1_g1 < INF) ? (min_d1_g1 + 1 + e) : INF);
    if (S_min >= INF) return res;

    int np = (int)pairs.size();
    vector<pair<int, int>> tasks;
    if (d == 1) {
        for (int p0 = 0; p0 < np; ++p0) tasks.push_back({p0, -1});
    } else {
        for (int p0 = 0; p0 < np; ++p0)
            for (int p1 = p0; p1 < np; ++p1)
                tasks.push_back({p0, p1});
    }

    int nt = (int)tasks.size();
    long long total_raw = 0;
    long long total_surv = 0;
    int global_new_g = INF;
    vector<TupleSample> global_samples;
    atomic<bool> found_no_lift{false};

    #pragma omp parallel
    {
        long long loc_raw = 0, loc_surv = 0;
        int loc_new_g = INF;
        vector<TupleSample> loc_samples;
        int l[8], c[8], rmax[8], qmin[8];
        int pack_lb[128];

        auto dfs = [&](auto& self, int idx, int start_p, int sl, int sc, int mc, int max_q_so_far) -> void {
            if (stop_on_no_lift && found_no_lift.load(memory_order_relaxed)) return;
            int rem = d - idx;
            if (rem > 0) {
                int max_add_l = rem * pairs[start_p].l;
                int max_final_S = sl + max_add_l + (sc + rem * Delta) / 2;
                if (max_final_S < S_min) return;
                if (max_q_so_far > max_final_S - g_d) return;
            }

            if (idx == d) {
                if (mc > sc / 2) return;
                int m2_hi = sc / 2;
                if (sl + m2_hi < S_min) return;
                for (int m2 = mc; m2 <= m2_hi; ++m2) {
                    int S = sl + m2;
                    if (S < S_min) continue;
                    loc_raw++;
                    int U_max = S - g_d;
                    if (max_q_so_far > U_max) continue;

                    pack_lb[0] = 0;
                    int max_pack_all = 0;
                    bool ok = true;
                    for (int mask = 1; mask <= full_mask; ++mask) {
                        int sq = 0, sci = 0;
                        for (int i = 0; i < d; ++i) {
                            if (mask & (1 << i)) {
                                sq += qmin[i];
                                sci += c[i];
                            }
                        }
                        int m2i = min_M2_I(d, c, m2, mask);
                        int lb = sq - Delta * max(0, sci - m2i);
                        if (lb < 0) lb = 0;
                        pack_lb[mask] = lb;
                        if (lb > max_pack_all) max_pack_all = lb;
                        if (lb > U_max) { ok = false; break; }
                    }
                    if (!ok) continue;

                    bool all_ok = true;
                    bool has_leaf = false;
                    int tuple_g_lb = g_d;
                    for (int j0 = 0; j0 < d; ++j0) {
                        if (l[j0] >= 1) {
                            has_leaf = true;
                            if (j0 > 0 && l[j0] == l[j0 - 1] && c[j0] == c[j0 - 1]) continue;
                            int gl = check_s1_min_g(Delta, e, oriented, d, l, c, rmax, qmin, m2, S, g_d, U_max, g_vec, delta_min, pack_lb, max_pack_all, j0);
                            if (gl >= INF) { all_ok = false; break; }
                            if (gl > tuple_g_lb) tuple_g_lb = gl;
                        }
                    }
                    if (!all_ok) continue;
                    if (!has_leaf && m2 >= 1) {
                        int gl = check_s1_min_g(Delta, e, oriented, d, l, c, rmax, qmin, m2, S, g_d, U_max, g_vec, delta_min, pack_lb, max_pack_all, -1);
                        if (gl >= INF) all_ok = false;
                        else if (gl > tuple_g_lb) tuple_g_lb = gl;
                    }
                    if (!all_ok) continue;

                    loc_surv++;
                    if (tuple_g_lb < loc_new_g) loc_new_g = tuple_g_lb;
                    if (stop_on_no_lift && tuple_g_lb <= g_d) {
                        found_no_lift.store(true, memory_order_relaxed);
                    }
                    if ((int)loc_samples.size() < max_samples) {
                        loc_samples.push_back({S, m2, max_pack_all, S - tuple_g_lb, tuple_g_lb,
                                               vector<int>(l, l + d), vector<int>(c, c + d)});
                    }
                    if (stop_on_no_lift && found_no_lift.load(memory_order_relaxed)) return;
                }
                return;
            }
            for (int pi = start_p; pi < np; ++pi) {
                l[idx] = pairs[pi].l;
                c[idx] = pairs[pi].c;
                rmax[idx] = pairs[pi].rmax;
                qmin[idx] = pairs[pi].qmin;
                self(self, idx + 1, pi, sl + l[idx], sc + c[idx], max(mc, c[idx]), max(max_q_so_far, qmin[idx]));
            }
        };

        #pragma omp for schedule(dynamic, 1)
        for (int ti = 0; ti < nt; ++ti) {
            if (stop_on_no_lift && found_no_lift.load(memory_order_relaxed)) continue;
            int p0 = tasks[ti].first;
            int p1 = tasks[ti].second;
            l[0] = pairs[p0].l; c[0] = pairs[p0].c; rmax[0] = pairs[p0].rmax; qmin[0] = pairs[p0].qmin;
            if (d == 1) {
                dfs(dfs, 1, p0, l[0], c[0], c[0], qmin[0]);
            } else {
                l[1] = pairs[p1].l; c[1] = pairs[p1].c; rmax[1] = pairs[p1].rmax; qmin[1] = pairs[p1].qmin;
                dfs(dfs, 2, p1, l[0] + l[1], c[0] + c[1], max(c[0], c[1]), max(qmin[0], qmin[1]));
            }
        }

        #pragma omp critical
        {
            total_raw += loc_raw;
            total_surv += loc_surv;
            if (loc_new_g < global_new_g) global_new_g = loc_new_g;
            for (auto& s : loc_samples) {
                if ((int)global_samples.size() < max_samples) global_samples.push_back(s);
            }
        }
    }

    res.raw_configs = total_raw;
    res.survivors = total_surv;
    res.new_g = global_new_g;
    res.samples = global_samples;
    return res;
}

static void run_kleene(const string& label, int Delta, int e, bool oriented, int delta_start, int max_d_eval = 7) {
    cout << "================================================================\n";
    cout << label << " (Delta=" << Delta << ", e=" << e << ", oriented=" << (oriented ? "true" : "false") << ")\n";
    int g[10];
    for (int d = 0; d <= Delta; ++d) {
        g[d] = (d >= delta_start) ? (d + 2 + e) : INF;
    }
    int delta_min = delta_start;

    for (int iter = 1; iter <= 60; ++iter) {
        while (delta_min <= Delta && g[delta_min] >= INF) delta_min++;
        if (delta_min > Delta) {
            cout << "  CLOSED 100%! All degrees d=1.." << Delta << " eliminated!\n";
            break;
        }
        cout << "  Iter " << iter << " (delta_min=" << delta_min << ", g=[";
        for (int d = 1; d <= Delta; ++d) {
            if (d > 1) cout << ",";
            if (g[d] >= INF) cout << "INF";
            else cout << g[d];
        }
        cout << "]):\n";

        bool changed = false;
        bool delta_bumped = false;

        for (int d = delta_min; d <= min(Delta, max_d_eval); ++d) {
            if (g[d] >= INF) continue;
            auto r = eval_degree(Delta, e, oriented, d, g, delta_min, 5);
            cout << "    d=" << d << ": raw=" << r.raw_configs << ", surv=" << r.survivors
                 << ", g: " << g[d] << " -> " << (r.new_g >= INF ? string("INF") : to_string(r.new_g)) << "\n" << flush;
            if (r.new_g > g[d]) {
                g[d] = r.new_g;
                changed = true;
                delta_bumped = true;
                break; // Full Gauss-Seidel: immediately restart from delta_min whenever any g[d] lifts!
            }
            if (r.survivors > 0 && r.survivors <= 5) {
                for (auto& s : r.samples) {
                    cout << "      sample: S=" << s.S << " m2=" << s.m2 << " pack=" << s.pack_full
                         << " U_max=" << s.U_max << " g_lb=" << s.g_lb << " l=(";
                    for (int i = 0; i < d; ++i) cout << (i ? "," : "") << s.l[i];
                    cout << ") c=(";
                    for (int i = 0; i < d; ++i) cout << (i ? "," : "") << s.c[i];
                    cout << ")\n";
                }
            }
        }

        if (!changed && !delta_bumped) {
            cout << "  FIXED POINT REACHED! Final delta_min=" << delta_min << ", g=[";
            for (int d = 1; d <= Delta; ++d) {
                if (d > 1) cout << ",";
                if (g[d] >= INF) cout << "INF";
                else cout << g[d];
            }
            cout << "]\n";
            break;
        }
    }
}

static void run_sink_dichotomy(bool oriented) {
    cout << "================================================================\n";
    cout << "Target 3.1: Odd-order " << (oriented ? "ORIENTED" : "GENERAL")
         << " Delta^+ <= 6 Single-Non-Sink-s1 Dichotomy (d_min = 1..6)\n";
    const int Delta = 6, e = 0;
    int g[10];
    for (int d = 1; d <= Delta; ++d) g[d] = d + 2;

    for (int d_min = 1; d_min <= Delta; ++d_min) {
        int g_d = g[d_min];
        while (true) {
            long long total_raw = 0, total_surv = 0;
            int next_g = INF;
            int max_k = min(4, d_min - 1);
            for (int k = 0; k <= max_k; ++k) {
                int d_ns = d_min - k;
                struct Pair { int l, c, rmax, qmin; };
                vector<Pair> pairs;
                for (int l = 0; l <= Delta; ++l) {
                    for (int c = 0; l + c <= Delta; ++c) {
                        int deg_lo = max(d_min, l + c);
                        int rmax = -1, qmin = INF;
                        for (int deg = deg_lo; deg <= Delta; ++deg) {
                            int r = deg - (l + c);
                            if (r > rmax) rmax = r;
                            int q = g[deg] - Delta * r - (r >= d_min - 1 ? 1 : 0);
                            if (q < 0) q = 0;
                            if (q < qmin) qmin = q;
                        }
                        if (rmax >= 0) pairs.push_back({l, c, rmax, qmin});
                    }
                }
                sort(pairs.begin(), pairs.end(), [](const Pair& a, const Pair& b) {
                    if (a.l != b.l) return a.l > b.l;
                    return a.c > b.c;
                });
                int np = (int)pairs.size();
                int S_min = max(g_d, d_min + g[d_min] + 1);
                int full_mask = (1 << d_min) - 1;
                int ns_mask = (1 << d_ns) - 1;

                int l[8], c[8], rmax[8], qmin[8];
                int pack_lb[128];
                for (int i = d_ns; i < d_min; ++i) { l[i] = c[i] = rmax[i] = qmin[i] = 0; }

                auto dfs = [&](auto& self, int idx, int start_p, int sl, int sc, int mc, int max_q) -> void {
                    int rem = d_ns - idx;
                    if (rem > 0) {
                        int max_S = sl + rem * pairs[start_p].l + (sc + rem * Delta) / 2;
                        if (max_S < S_min) return;
                        if (max_q > max_S - g_d) return;
                    }
                    if (idx == d_ns) {
                        if (mc > sc / 2) return;
                        int m2_hi = sc / 2;
                        if (sl + m2_hi < S_min) return;
                        for (int m2 = mc; m2 <= m2_hi; ++m2) {
                            int S = sl + m2;
                            if (S < S_min) continue;
                            total_raw++;
                            int U_max = S - g_d;
                            if (max_q > U_max) continue;
                            pack_lb[0] = 0;
                            int max_pack_all = 0;
                            bool ok = true;
                            for (int mask = 1; mask <= ns_mask; ++mask) {
                                int sq = 0, sci = 0;
                                for (int i = 0; i < d_ns; ++i) {
                                    if (mask & (1 << i)) { sq += qmin[i]; sci += c[i]; }
                                }
                                int m2i = min_M2_I(d_ns, c, m2, mask);
                                int lb = sq - Delta * max(0, sci - m2i);
                                if (lb < 0) lb = 0;
                                pack_lb[mask] = lb;
                                if (lb > max_pack_all) max_pack_all = lb;
                                if (lb > U_max) { ok = false; break; }
                            }
                            if (!ok) continue;
                            for (int mask = ns_mask + 1; mask <= full_mask; ++mask) {
                                pack_lb[mask] = pack_lb[mask & ns_mask];
                            }
                            int best_g_over_s1 = INF;
                            for (int j0 = 0; j0 < d_ns; ++j0) {
                                if (l[j0] >= 1) {
                                    if (j0 > 0 && l[j0] == l[j0-1] && c[j0] == c[j0-1]) continue;
                                    int gl = check_s1_min_g(Delta, e, oriented, d_min, l, c, rmax, qmin, m2, S, g_d, U_max, g, d_min, pack_lb, max_pack_all, j0);
                                    if (gl < best_g_over_s1) best_g_over_s1 = gl;
                                }
                            }
                            if (m2 >= 1) {
                                int gl = check_s1_min_g(Delta, e, oriented, d_min, l, c, rmax, qmin, m2, S, g_d, U_max, g, d_min, pack_lb, max_pack_all, -1);
                                if (gl < best_g_over_s1) best_g_over_s1 = gl;
                            }
                            if (best_g_over_s1 < INF) {
                                total_surv++;
                                if (best_g_over_s1 < next_g) next_g = best_g_over_s1;
                            }
                        }
                        return;
                    }
                    for (int pi = start_p; pi < np; ++pi) {
                        l[idx] = pairs[pi].l; c[idx] = pairs[pi].c;
                        rmax[idx] = pairs[pi].rmax; qmin[idx] = pairs[pi].qmin;
                        self(self, idx + 1, pi, sl + l[idx], sc + c[idx], max(mc, c[idx]), max(max_q, qmin[idx]));
                    }
                };
                dfs(dfs, 0, 0, 0, 0, 0, 0);
            }
            cout << "  d_min=" << d_min << " (g=" << g_d << "): raw=" << total_raw << ", surv=" << total_surv
                 << ", next_g=" << (next_g >= INF ? string("INF") : to_string(next_g)) << "\n" << flush;
            if (total_surv == 0) {
                g[d_min] = INF;
                break;
            }
            if (next_g > g_d) {
                g_d = next_g;
                g[d_min] = g_d;
            } else {
                break;
            }
        }
    }
}

int main(int argc, char** argv) {
    string mode = (argc > 1) ? argv[1] : "all";
    int max_d = (argc > 2) ? stoi(argv[2]) : 7;
    if (mode == "all" || mode == "even_gen_d6") {
        run_kleene("1. Even-order GENERAL Delta^+ <= 6 (Thm 3.G)", 6, 1, false, 1, min(6, max_d));
    }
    if (mode == "all" || mode == "odd_gen_d6") {
        run_kleene("2. Odd-order SF GENERAL Delta^+ <= 6 (Thm 2.G)", 6, 0, false, 1, min(6, max_d));
    }
    if (mode == "all" || mode == "even_ori_d7") {
        run_kleene("3. Even-order ORIENTED Delta^+ <= 7 (TARGET 2 PRIMARY!)", 7, 1, true, 1, min(7, max_d));
    }
    if (mode == "all" || mode == "even_gen_d7") {
        run_kleene("4. Even-order GENERAL Delta^+ <= 7 (TARGET 2.3)", 7, 1, false, 1, min(7, max_d));
    }
    if (mode == "all" || mode == "odd_ori_d7") {
        run_kleene("5. Odd-order SF ORIENTED Delta^+ <= 7 (TARGET 3.2)", 7, 0, true, 1, min(7, max_d));
    }
    if (mode == "sink_gen_d6") {
        run_sink_dichotomy(false);
    }
    if (mode == "sink_ori_d6") {
        run_sink_dichotomy(true);
    }
    if (mode == "even_ori_d7_probe7") {
        int g[10] = {INF, INF, INF, INF, INF, 18, 14, 10};
        auto r = eval_degree(7, 1, true, 7, g, 5, 5, true);
        cout << "even_ori_d7 d=7 probe (g=[INF,INF,INF,INF,18,14,10]): raw_checked=" << r.raw_configs
             << " surv_found=" << r.survivors << " new_g=" << (r.new_g >= INF ? string("INF") : to_string(r.new_g)) << "\n";
        for (auto& s : r.samples) {
            cout << "  witness: S=" << s.S << " m2=" << s.m2 << " pack=" << s.pack_full
                 << " U_max=" << s.U_max << " g_lb=" << s.g_lb << " l=(";
            for (int i = 0; i < 7; ++i) cout << (i ? "," : "") << s.l[i];
            cout << ") c=(";
            for (int i = 0; i < 7; ++i) cout << (i ? "," : "") << s.c[i];
            cout << ")\n";
        }
    }
    return 0;
}
