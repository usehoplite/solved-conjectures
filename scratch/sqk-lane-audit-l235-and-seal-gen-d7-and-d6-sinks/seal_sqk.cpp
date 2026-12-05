#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

using namespace std;

static constexpr int INF = 1000000;

struct Bucket {
    int l, c, r, deg, q;
};

struct Config {
    int Delta;
    int e_parity;      // 1 = even, 0 = odd
    bool oriented;     // true = no digons, false = arbitrary digons
    bool allow_sinks;  // true = Single-Non-Sink-s1 Dichotomy (w_i may have deg=0; existential non-sink s1)
    int d_min_nonsink; // minimum non-sink out-degree when allow_sinks is true (else 1)
};

struct PassResult {
    int64_t raw_checked = 0;
    int64_t pruned_nodes = 0;
    int64_t survivors = 0;
    int min_g = INF;
    int min_S = INF;
    double elapsed_sec = 0.0;
};

struct PackInfo {
    int u_all;
    int u_excl[9];
    int u_sub[512]; // u_sub[mask] = max over nonempty I subseteq mask of U_pack(I)
};

static inline PackInfo compute_packing(int d, int Delta, const int* c, const int* q, int m2, int sum_c) {
    PackInfo info;
    info.u_all = 0;
    for (int k = 0; k < d; ++k) info.u_excl[k] = 0;
    int full_mask = (1 << d) - 1;
    memset(info.u_sub, 0, sizeof(int) * (full_mask + 1));

    int pos_idx[9];
    int npos = 0;
    for (int i = 0; i < d; ++i) {
        if (q[i] > 0) pos_idx[npos++] = i;
    }
    if (npos == 0) return info;

    int total_masks = 1 << npos;
    for (int mask = 1; mask < total_masks; ++mask) {
        int sum_q = 0, c_I = 0, c_max = 0, sz = 0;
        int orig_mask = 0;
        for (int b = 0; b < npos; ++b) {
            if (mask & (1 << b)) {
                int i = pos_idx[b];
                sum_q += q[i];
                c_I += c[i];
                if (c[i] > c_max) c_max = c[i];
                sz++;
                orig_mask |= (1 << i);
            }
        }
        int c_bar = sum_c - c_I;
        int m2_lb1 = c_max;
        int m2_lb2 = (c_I + sz - 1) / sz;
        int m2_lb3 = m2 - (c_bar / 2);
        int m2_min = max({m2_lb1, m2_lb2, m2_lb3});
        int overlap = c_I - m2_min;
        if (overlap < 0) overlap = 0;
        int val = sum_q - Delta * overlap;
        if (val > 0) {
            if (val > info.u_sub[orig_mask]) info.u_sub[orig_mask] = val;
        }
        if (val > info.u_all) info.u_all = val;
        if (val > 0) {
            for (int k = 0; k < d; ++k) {
                if (!(orig_mask & (1 << k))) {
                    if (val > info.u_excl[k]) info.u_excl[k] = val;
                }
            }
        }
    }
    // SOS DP over subsets of {0..d-1} so u_sub[mask] = max_{I <= mask} U_pack(I)
    for (int bit = 0; bit < d; ++bit) {
        for (int m = 0; m <= full_mask; ++m) {
            if (m & (1 << bit)) {
                int prev = info.u_sub[m ^ (1 << bit)];
                if (prev > info.u_sub[m]) info.u_sub[m] = prev;
            }
        }
    }
    return info;
}

static bool check_s1_location(
    const Config& cfg,
    int d,
    const int* g_cur,
    const int* l,
    const int* c,
    int m2,
    int sum_c,
    int S_val,
    const PackInfo& pack,
    int loc_k,
    int& out_g_lb
) {
    int gd = g_cur[d];
    int e = cfg.e_parity;
    int Delta = cfg.Delta;
    int min_d1 = cfg.allow_sinks ? cfg.d_min_nonsink : 1;

    bool any_feasible = false;
    int best_g_lb = INF;

    int full_mask = (1 << d) - 1;
    int max_win_allowed = d;
    if (cfg.oriented) {
        if (loc_k >= 0) max_win_allowed = d - 1;
        else max_win_allowed = d - 2;
    }

    for (int win_mask = 0; win_mask <= full_mask; ++win_mask) {
        if (cfg.oriented && loc_k >= 0 && (win_mask & (1 << loc_k))) continue;
        int w_in = __builtin_popcount(win_mask);
        if (w_in > max_win_allowed) continue;

        int l_win = 0, c_win = 0;
        for (int j = 0; j < d; ++j) {
            if (win_mask & (1 << j)) {
                l_win += l[j];
                c_win += c[j];
            }
        }
        int sboth_max = l_win + min(m2, c_win / 2);
        if (loc_k >= 0 && (win_mask & (1 << loc_k))) sboth_max -= 1;
        if (sboth_max < 0) sboth_max = 0;

        int rem_mask = full_mask ^ win_mask;

        // Exact sv_mask reduction: any bucket j in rem_mask with eff_l >= 1
        // increases -c_sv + u_sv by >= eff_l - 1 >= 0 when added, so never helps relax any bound.
        // Buckets with eff_l == 0 && c[j] == 0 always decrease -c_sv + u_sv by 1, so including ALL is optimal.
        int free_sv_mask = 0;
        int branch_sv_mask = 0;
        for (int j = 0; j < d; ++j) {
            if (!(rem_mask & (1 << j))) continue;
            int eff_l = l[j] - ((j == loc_k) ? 1 : 0);
            if (eff_l == 0) {
                if (c[j] == 0) free_sv_mask |= (1 << j);
                else branch_sv_mask |= (1 << j);
            }
        }

        for (int beta = 0; beta <= 1; ++beta) {
            int sv_iter_mask = (beta == 0) ? 0 : branch_sv_mask;
            int sv_base = (beta == 0) ? 0 : free_sv_mask;

            for (int sub = sv_iter_mask; ; sub = (sub - 1) & sv_iter_mask) {
                int sv_mask = sv_base | sub;
                int c_sv = __builtin_popcount(sv_mask);

                int u_sv = 0;
                if (sv_mask != 0) {
                    int l_sv = 0, c_sv_sum = 0, c_sv_max = 0;
                    for (int j = 0; j < d; ++j) {
                        if (sv_mask & (1 << j)) {
                            l_sv += l[j];
                            c_sv_sum += c[j];
                            if (c[j] > c_sv_max) c_sv_max = c[j];
                        }
                    }
                    int c_sv_bar = sum_c - c_sv_sum;
                    int m2_sv = max({c_sv_max, (c_sv_sum + c_sv - 1) / c_sv, m2 - (c_sv_bar / 2)});
                    u_sv = l_sv + m2_sv;
                    if (loc_k >= 0) {
                        if (sv_mask & (1 << loc_k)) u_sv -= 1;
                    } else {
                        if (m2_sv > 0) u_sv -= 1;
                    }
                    if (u_sv < 0) u_sv = 0;
                }

                int d1_start = max(min_d1, beta + w_in);
                for (int d1 = d1_start; d1 <= Delta; ++d1) {
                    int gd1 = g_cur[d1];
                    if (gd1 >= INF) continue;
                    int w_out = d1 - beta - w_in;

                    int u_lb = max(pack.u_all, w_out);
                    if (loc_k >= 0) {
                        int u_ex = pack.u_excl[loc_k] + w_out;
                        if (u_ex > u_lb) u_lb = u_ex;
                    }
                    int g_ub = S_val - u_lb;
                    if (g_ub < gd) continue;

                    // Exact U_new lower bound: for any I <= rem_mask (= {0..d-1} \ W_in),
                    // (L_i U C_i) <= S', so Q_I \ N^+(s1) <= U_new!
                    // If loc_k >= 0 and k not in I, Q_I is 100% disjoint from N^+(s1), so |U_new| >= U_pack(I).
                    int u_new_lb = max(0, pack.u_sub[rem_mask] - w_out);
                    if (loc_k >= 0) {
                        int rem_no_k = rem_mask & ~(1 << loc_k);
                        if (pack.u_sub[rem_no_k] > u_new_lb) u_new_lb = pack.u_sub[rem_no_k];
                    }

                    // Thm 1.1++ (unconditional): S_val >= d + gd1 + 2 + e + w_out - c_sv + b + u_new + u_sv
                    int base_keep = d + gd1 + 2 + e - c_sv + u_sv;
                    int b_hi = min(sboth_max, S_val - (base_keep + w_out + u_new_lb));
                    if (b_hi < 0) continue;

                    // Thm 1.1-Zero (Thm 1.1++ + Thm 1.1-Keep via U(v)\N^+(s1) = U_new U U_rem, U_rem <= U(s1) cap B_2'):
                    // Whenever b < b_thresh, adding Thm 1.1++ and Thm 1.1-Keep cancels b and w_out completely:
                    //   |S| - |U(v)| >= base_keep = d + gd1 + 2 + e - c_sv + u_sv !
                    // If b >= b_thresh, b_hi must be >= b_thresh (and S_val >= base_keep + w_out + b_thresh + u_new_lb).
                    int b_thresh = d + gd + gd1 + 2 * w_out + e - 2;
                    int this_g_lb = gd;
                    if (b_hi < b_thresh) {
                        if (g_ub < base_keep) continue;
                        if (base_keep > this_g_lb) this_g_lb = base_keep;
                    } else {
                        // Either b < b_thresh (requires g_ub >= base_keep) OR b >= b_thresh (feasible since b_hi >= b_thresh)
                        // So the tuple can survive via b >= b_thresh with g_lb = gd.
                    }
                    any_feasible = true;
                    if (this_g_lb < best_g_lb) best_g_lb = this_g_lb;
                    if (best_g_lb == gd) {
                        out_g_lb = gd;
                        return true;
                    }
                }

                if (sub == 0) break;
            }
        }
    }

    if (any_feasible) out_g_lb = best_g_lb;
    return any_feasible;
}

static void evaluate_tuple(
    const Config& cfg,
    int d,
    const int* g_cur,
    const int* S_cur,
    const Bucket* b,
    int g_target,
    PassResult& res
) {
    res.raw_checked++;
    int l[9], c[9], q[9];
    int sum_l = 0, sum_c = 0, max_c = 0;
    for (int i = 0; i < d; ++i) {
        l[i] = b[i].l;
        c[i] = b[i].c;
        q[i] = b[i].q;
        sum_l += l[i];
        sum_c += c[i];
        if (c[i] > max_c) max_c = c[i];
    }

    int m2_lo = max_c;
    int m2_hi = sum_c / 2;
    if (m2_lo > m2_hi) return;

    int gd = g_cur[d];
    int Sd = S_cur[d];
    int q_c0 = 0, max_q_cpos = 0;
    for (int i = 0; i < d; ++i) {
        if (c[i] == 0) q_c0 += q[i];
        else if (q[i] > max_q_cpos) max_q_cpos = q[i];
    }
    int quick_u_lb = q_c0 + max_q_cpos;

    for (int m2 = m2_lo; m2 <= m2_hi; ++m2) {
        int S_val = sum_l + m2;
        if (S_val < Sd) continue;
        if (S_val - quick_u_lb < gd) continue;

        PackInfo pack = compute_packing(d, cfg.Delta, c, q, m2, sum_c);
        if (S_val - pack.u_all < gd) continue;

        if (!cfg.allow_sinks) {
            bool all_ok = true;
            int tuple_g_lb = gd;
            for (int k = 0; k < d; ++k) {
                if (l[k] == 0) continue;
                if (k > 0 && b[k].l == b[k-1].l && b[k].c == b[k-1].c && b[k].q == b[k-1].q) continue;
                int g_lb = gd;
                if (!check_s1_location(cfg, d, g_cur, l, c, m2, sum_c, S_val, pack, k, g_lb)) {
                    all_ok = false;
                    break;
                }
                if (g_lb > tuple_g_lb) tuple_g_lb = g_lb;
                if (tuple_g_lb > S_val - pack.u_all) {
                    all_ok = false;
                    break;
                }
                if (g_target < INF && tuple_g_lb > g_target) {
                    all_ok = false;
                    break;
                }
            }
            if (!all_ok) continue;

            if (m2 > 0) {
                int g_lb = gd;
                if (!check_s1_location(cfg, d, g_cur, l, c, m2, sum_c, S_val, pack, -1, g_lb)) {
                    continue;
                }
                if (g_lb > tuple_g_lb) tuple_g_lb = g_lb;
                if (tuple_g_lb > S_val - pack.u_all) continue;
                if (g_target < INF && tuple_g_lb > g_target) continue;
            }

            res.survivors++;
            if (tuple_g_lb < res.min_g) res.min_g = tuple_g_lb;
            if (S_val < res.min_S) res.min_S = S_val;
        } else {
            bool any_ok = false;
            int tuple_g_lb = INF;
            for (int k = 0; k < d; ++k) {
                if (l[k] == 0) continue;
                if (k > 0 && b[k].l == b[k-1].l && b[k].c == b[k-1].c && b[k].q == b[k-1].q) continue;
                int g_lb = gd;
                if (check_s1_location(cfg, d, g_cur, l, c, m2, sum_c, S_val, pack, k, g_lb)) {
                    if (g_lb <= S_val - pack.u_all) {
                        any_ok = true;
                        if (g_lb < tuple_g_lb) tuple_g_lb = g_lb;
                    }
                }
            }
            if (m2 > 0) {
                int g_lb = gd;
                if (check_s1_location(cfg, d, g_cur, l, c, m2, sum_c, S_val, pack, -1, g_lb)) {
                    if (g_lb <= S_val - pack.u_all) {
                        any_ok = true;
                        if (g_lb < tuple_g_lb) tuple_g_lb = g_lb;
                    }
                }
            }
            if (!any_ok) continue;
            if (g_target < INF && tuple_g_lb > g_target) continue;

            res.survivors++;
            if (tuple_g_lb < res.min_g) res.min_g = tuple_g_lb;
            if (S_val < res.min_S) res.min_S = S_val;
        }
    }
}

static vector<Bucket> build_buckets(const Config& cfg, const int* g_cur, const int* S_cur, bool deduplicate_lc = true) {
    vector<Bucket> v;
    int Delta = cfg.Delta;
    if (cfg.allow_sinks) {
        v.push_back({0, 0, 0, 0, 0});
    }
    int min_deg = cfg.allow_sinks ? cfg.d_min_nonsink : 1;
    for (int deg = min_deg; deg <= Delta; ++deg) {
        if (g_cur[deg] >= INF) continue;
        for (int l = 0; l <= deg; ++l) {
            for (int c = 0; c <= deg - l; ++c) {
                int r = deg - l - c;
                int q = max(0, S_cur[deg] - 1 - r * Delta);
                v.push_back({l, c, r, deg, q});
            }
        }
    }
    if (deduplicate_lc) {
        // Exact dominance: for fixed (l, c), a larger q only tightens every packing/U_new bound
        // (never relaxes survival or lowers min_g / min_S). Keep only the minimum q per (l, c).
        int best_q[10][10];
        Bucket best_b[10][10];
        for (int i = 0; i <= Delta; ++i)
            for (int j = 0; j <= Delta; ++j) best_q[i][j] = INF;
        for (const auto& bk : v) {
            if (bk.q < best_q[bk.l][bk.c]) {
                best_q[bk.l][bk.c] = bk.q;
                best_b[bk.l][bk.c] = bk;
            }
        }
        v.clear();
        for (int i = 0; i <= Delta; ++i)
            for (int j = 0; j <= Delta - i; ++j)
                if (best_q[i][j] < INF) v.push_back(best_b[i][j]);
    }
    sort(v.begin(), v.end(), [](const Bucket& a, const Bucket& b) {
        int sa = 2 * a.l + a.c;
        int sb = 2 * b.l + b.c;
        if (sa != sb) return sa > sb;
        if (a.q != b.q) return a.q < b.q;
        if (a.l != b.l) return a.l > b.l;
        if (a.c != b.c) return a.c > b.c;
        return a.r < b.r;
    });
    return v;
}

static PassResult run_degree_pass(
    const Config& cfg,
    int d,
    const int* g_cur,
    const int* S_cur,
    bool use_pruning,
    int g_target = INF,
    bool deduplicate_lc = true
) {
    auto t0 = chrono::steady_clock::now();
    PassResult res;
    vector<Bucket> alphabet = build_buckets(cfg, g_cur, S_cur, deduplicate_lc);
    int A = (int)alphabet.size();
    if (A == 0) return res;

    vector<int> max_2l_c(A + 1, 0);
    vector<int> max_c_suf(A + 1, 0);
    for (int i = A - 1; i >= 0; --i) {
        max_2l_c[i] = max(max_2l_c[i + 1], 2 * alphabet[i].l + alphabet[i].c);
        max_c_suf[i] = max(max_c_suf[i + 1], alphabet[i].c);
    }

    int Sd = S_cur[d];
    int gd = g_cur[d];

    // Sound lower bound on |U(v)| from already-chosen buckets:
    // Take I = {i < pos : c_i == 0} U {argmax_{i < pos, c_i > 0} q_i}.
    // Then c_I = max_{i in I} c_i <= M2_min(I), so overlap = 0 and |U(v)| >= cur_q_c0 + cur_max_q_cpos!
    int64_t total_raw = 0, total_pruned = 0, total_surv = 0;
    int global_min_g = INF, global_min_S = INF;

    #pragma omp parallel for schedule(dynamic, 1) reduction(+:total_raw,total_pruned,total_surv) reduction(min:global_min_g,global_min_S)
    for (int idx0 = 0; idx0 < A; ++idx0) {
        PassResult local_res;
        Bucket cur[9];
        if (use_pruning) {
            int max_S_0 = (d * max_2l_c[idx0]) / 2;
            if (max_S_0 < Sd) {
                local_res.pruned_nodes++;
                total_pruned += local_res.pruned_nodes;
                continue;
            }
        }
        cur[0] = alphabet[idx0];
        int init_q_c0 = (alphabet[idx0].c == 0) ? alphabet[idx0].q : 0;
        int init_max_q_cpos = (alphabet[idx0].c > 0) ? alphabet[idx0].q : 0;

        auto dfs = [&](auto&& self, int pos, int start_idx, int cur_l, int cur_c, int cur_max_c, int cur_q_c0, int cur_max_q_cpos) -> void {
            if (pos == d) {
                evaluate_tuple(cfg, d, g_cur, S_cur, cur, g_target, local_res);
                return;
            }
            int rem = d - pos;
            int cur_u_lb = cur_q_c0 + cur_max_q_cpos;
            if (use_pruning) {
                int max_2S = 2 * cur_l + cur_c + rem * max_2l_c[start_idx];
                int max_S = max_2S / 2;
                if (max_S < Sd) {
                    local_res.pruned_nodes++;
                    return;
                }
                if (max_S - cur_u_lb < gd) {
                    local_res.pruned_nodes++;
                    return;
                }
                if (cur_c + rem * max_c_suf[start_idx] < 2 * cur_max_c) {
                    local_res.pruned_nodes++;
                    return;
                }
            }
            for (int idx = start_idx; idx < A; ++idx) {
                if (use_pruning) {
                    int max_2S_here = 2 * cur_l + cur_c + rem * max_2l_c[idx];
                    int max_S_here = max_2S_here / 2;
                    if (max_S_here < Sd || max_S_here - cur_u_lb < gd) {
                        local_res.pruned_nodes++;
                        break;
                    }
                }
                cur[pos] = alphabet[idx];
                int next_q_c0 = cur_q_c0 + (alphabet[idx].c == 0 ? alphabet[idx].q : 0);
                int next_max_q_cpos = (alphabet[idx].c > 0 && alphabet[idx].q > cur_max_q_cpos) ? alphabet[idx].q : cur_max_q_cpos;
                self(self, pos + 1, idx,
                     cur_l + alphabet[idx].l,
                     cur_c + alphabet[idx].c,
                     max(cur_max_c, alphabet[idx].c),
                     next_q_c0,
                     next_max_q_cpos);
            }
        };

        dfs(dfs, 1, idx0, alphabet[idx0].l, alphabet[idx0].c, alphabet[idx0].c, init_q_c0, init_max_q_cpos);
        total_raw += local_res.raw_checked;
        total_pruned += local_res.pruned_nodes;
        total_surv += local_res.survivors;
        if (local_res.min_g < global_min_g) global_min_g = local_res.min_g;
        if (local_res.min_S < global_min_S) global_min_S = local_res.min_S;
    }
    res.raw_checked = total_raw;
    res.pruned_nodes = total_pruned;
    res.survivors = total_surv;
    res.min_g = global_min_g;
    res.min_S = global_min_S;
    auto t1 = chrono::steady_clock::now();
    res.elapsed_sec = chrono::duration<double>(t1 - t0).count();
    return res;
}

static void run_kleene(const string& label, Config cfg, int max_d_run = -1, bool witness_d_top = false) {
    if (max_d_run < 0) max_d_run = cfg.Delta;
    cout << "=== " << label << " (Delta=" << cfg.Delta
         << ", e=" << cfg.e_parity
         << ", ori=" << (cfg.oriented ? 1 : 0)
         << ", sinks=" << (cfg.allow_sinks ? 1 : 0)
         << ", dmin=" << cfg.d_min_nonsink << ") ===\n";

    int g[10], Smin[10];
    for (int d = 0; d <= 9; ++d) { g[d] = INF; Smin[d] = INF; }
    int d_start = cfg.allow_sinks ? cfg.d_min_nonsink : 1;
    for (int d = d_start; d <= cfg.Delta; ++d) {
        g[d] = d + 2 + cfg.e_parity;
        Smin[d] = d + 2 + cfg.e_parity;
    }
    auto apply_global_Smin = [&]() {
        // Exact analytical lower bound on S_min(d) from Thm 1.1++ + bucket capacity:
        // For any v of degree d and non-sink s1 in S_init(v) of degree d1:
        //   beta=0 => c_sv=0 => |S| >= d + g(d1) + 2 + e + w_out >= d + g(d1) + 2 + e.
        //   beta=1 => w_in + w_out = d1 - 1, c_sv <= d - w_in.
        //   Let s0 = |{j in W_sv : l_j=0, c_j=0}|, sc = |{j in W_sv : l_j=0, c_j>=1}|, sl = c_sv - s0 - sc.
        //   Then u_sv >= sl + (sc > 0 ? 1 : 0) - 1 (at most -1 for s1), so c_sv - u_sv <= s0 + sc + 1 - (sc>0?1:0)
        //   Wait: if sc > 0 and sl == 0, u_sv >= 1 - 1 = 0, so c_sv - u_sv <= s0 + sc;
        //   if sl >= 1, u_sv >= sl + (sc>0?1:0) - 1, so c_sv - u_sv <= s0 + sc + 1 - (sc>0?1:0).
        //   Meanwhile capacity: |S| <= (d - s0)*Delta - (sc*Delta)/2? Specifically:
        //   2|S| = 2*sum(l) + 2*m2 <= 2*sum(l) + sum(c) <= 2*(d - s0 - sc)*Delta + sc*Delta = (2*(d - s0) - sc)*Delta.
        //   Also if sc > 0, m2 >= 1 so sum(c) >= 2.
        for (int d = d_start; d <= cfg.Delta; ++d) {
            if (g[d] >= INF) continue;
            int best_d_S = INF;
            for (int d1 = d_start; d1 <= cfg.Delta; ++d1) {
                if (g[d1] >= INF) continue;
                // beta = 0:
                {
                    int lb0 = d + g[d1] + 2 + cfg.e_parity;
                    if (lb0 < best_d_S) best_d_S = lb0;
                }
                // beta = 1:
                int max_win = min(d, d1 - 1);
                for (int w_in = 0; w_in <= max_win; ++w_in) {
                    int w_out = d1 - 1 - w_in;
                    int rem = d - w_in;
                    for (int s0 = 0; s0 <= rem; ++s0) {
                        for (int sc = 0; sc <= rem - s0; ++sc) {
                            int cap_S = ((2 * (d - s0) - sc) * cfg.Delta) / 2;
                            if (cap_S < g[d]) continue;
                            int max_csv_minus_usv = s0 + sc + (sc == 0 ? 1 : 0);
                            if (max_csv_minus_usv > rem) max_csv_minus_usv = rem;
                            int lb1 = d + g[d1] + 2 + cfg.e_parity + w_out - max_csv_minus_usv;
                            if (lb1 <= cap_S && lb1 < best_d_S) best_d_S = lb1;
                        }
                    }
                }
            }
            if (best_d_S < INF && best_d_S > Smin[d]) Smin[d] = best_d_S;
        }
    };
    apply_global_Smin();

    auto iterate_up_to = [&](int top_d, int max_iters) {
        for (int it = 1; it <= max_iters; ++it) {
            apply_global_Smin();
            bool changed = false;
            int g_next[10], S_next[10];
            memcpy(g_next, g, sizeof(g));
            memcpy(S_next, Smin, sizeof(Smin));

            cout << "  Iter " << it << " (top_d=" << top_d << ") g=[";
            for (int d = 1; d <= cfg.Delta; ++d) cout << (d>1?",":"") << (g[d]>=INF?-1:g[d]);
            cout << "] S=[";
            for (int d = 1; d <= cfg.Delta; ++d) cout << (d>1?",":"") << (Smin[d]>=INF?-1:Smin[d]);
            cout << "]\n";

            for (int d = d_start; d <= top_d; ++d) {
                if (g[d] >= INF) continue;
                PassResult r = run_degree_pass(cfg, d, g, Smin, true, INF);
                cout << "    d=" << d << ": raw=" << r.raw_checked
                     << " pruned=" << r.pruned_nodes
                     << " surv=" << r.survivors
                     << " new_g=" << (r.min_g>=INF?-1:r.min_g)
                     << " new_S=" << (r.min_S>=INF?-1:r.min_S)
                     << " (" << r.elapsed_sec << "s)\n" << flush;
                if (r.survivors == 0) {
                    if (g_next[d] < INF) { g_next[d] = INF; S_next[d] = INF; changed = true; }
                } else {
                    if (r.min_g > g_next[d]) { g_next[d] = r.min_g; changed = true; }
                    if (r.min_S > S_next[d]) { S_next[d] = r.min_S; changed = true; }
                }
            }
            memcpy(g, g_next, sizeof(g));
            memcpy(Smin, S_next, sizeof(Smin));
            if (!changed) break;
        }
    };

    for (int phase = d_start; phase <= max_d_run; ++phase) {
        if (phase == cfg.Delta && witness_d_top && g[cfg.Delta] < INF) {
            int gt = g[cfg.Delta];
            PassResult rw = run_degree_pass(cfg, cfg.Delta, g, Smin, true, gt);
            cout << "  Witness check d=" << cfg.Delta << " g<=" << gt
                 << ": raw=" << rw.raw_checked << " surv=" << rw.survivors
                 << " (" << rw.elapsed_sec << "s)\n" << flush;
            if (rw.survivors == 0) {
                g[cfg.Delta] = gt + 1;
                if (Smin[cfg.Delta] < g[cfg.Delta]) Smin[cfg.Delta] = g[cfg.Delta];
                iterate_up_to(cfg.Delta - 1, 20);
            }
        }
        iterate_up_to(phase, 20);
    }

    bool all_closed = true;
    int delta_min_out = INF;
    for (int d = d_start; d <= cfg.Delta; ++d) {
        if (g[d] < INF) {
            all_closed = false;
            if (d < delta_min_out) delta_min_out = d;
        }
    }
    if (all_closed) {
        cout << "  => RESULT: ALL DEGREES CLOSED TO 0! 100% SEALED!\n\n";
    } else if (cfg.allow_sinks && g[cfg.d_min_nonsink] >= INF) {
        cout << "  => RESULT: d_min=" << cfg.d_min_nonsink << " CLOSED TO 0! SEALED!\n\n";
    } else {
        cout << "  => RESULT: OPEN (min surviving d=" << delta_min_out << ")\n\n";
    }
}

static int run_diff_test() {
    cout << "=== DIFFERENTIAL PRUNING SOUNDNESS TEST (Brute Force vs Fast BnB) ===\n";
    struct TestCase {
        string name;
        Config cfg;
        int d;
        int dmin_open;
    };
    vector<TestCase> cases = {
        {"Even Ori D<=7 d=3 dmin=2", {7, 1, true, false, 1}, 3, 2},
        {"Even Gen D<=7 d=3 dmin=2", {7, 1, false, false, 1}, 3, 2},
        {"Even Ori D<=7 d=4 dmin=3", {7, 1, true, false, 1}, 4, 3},
        {"Even Gen D<=7 d=4 dmin=4", {7, 1, false, false, 1}, 4, 4},
        {"Odd SF Ori D<=7 d=4 dmin=3", {7, 0, true, false, 1}, 4, 3},
        {"Odd SF Gen D<=7 d=4 dmin=4", {7, 0, false, false, 1}, 4, 4},
        {"Odd Gen Sink D<=6 d=4 dmin=3", {6, 0, false, true, 3}, 4, 3},
    };
    int fails = 0;
    for (auto& tc : cases) {
        int g[10], Smin[10];
        for (int k = 0; k <= 9; ++k) { g[k] = INF; Smin[k] = INF; }
        for (int k = tc.dmin_open; k <= tc.cfg.Delta; ++k) {
            g[k] = k + 2 + tc.cfg.e_parity;
            Smin[k] = k + 2 + tc.cfg.e_parity;
        }
        PassResult fast = run_degree_pass(tc.cfg, tc.d, g, Smin, true, INF, true);
        PassResult fast_nodedup = run_degree_pass(tc.cfg, tc.d, g, Smin, true, INF, false);
        PassResult brute = run_degree_pass(tc.cfg, tc.d, g, Smin, false, INF, false);
        bool ok = (fast_nodedup.survivors == brute.survivors &&
                   fast_nodedup.min_g == brute.min_g &&
                   fast_nodedup.min_S == brute.min_S &&
                   ((fast.survivors > 0) == (brute.survivors > 0)) &&
                   fast.min_g == brute.min_g &&
                   fast.min_S == brute.min_S);
        cout << "  " << tc.name << ": fast=(surv=" << fast.survivors
             << ", g=" << (fast.min_g>=INF?-1:fast.min_g)
             << ", S=" << (fast.min_S>=INF?-1:fast.min_S) << ") brute=(surv="
             << brute.survivors << ", g=" << (brute.min_g>=INF?-1:brute.min_g)
             << ", S=" << (brute.min_S>=INF?-1:brute.min_S) << ") -> "
             << (ok ? "EXACT MATCH" : "MISMATCH!") << "\n";
        if (!ok) fails++;
    }
    return fails;
}

int main(int argc, char** argv) {
    string mode = (argc > 1) ? argv[1] : "all";
    if (mode == "diff" || mode == "all") {
        int f = run_diff_test();
        if (f > 0) return 1;
    }
    if (mode == "l235" || mode == "all") {
        run_kleene("Even-Order Oriented Delta<=7", {7, 1, true, false, 1});
        run_kleene("Even-Order GENERAL Delta<=7 (Arbitrary Digons)", {7, 1, false, false, 1});
        run_kleene("Odd-Order SF Oriented Delta<=7", {7, 0, true, false, 1}, -1, true);
        for (int dmin = 1; dmin <= 6; ++dmin) {
            run_kleene("Odd-Order Gen Delta<=6 Single-Non-Sink-s1 dmin=" + to_string(dmin),
                       {6, 0, false, true, dmin}, 6);
        }
    }
    if (mode == "d6_sink") {
        for (int dmin = 1; dmin <= 6; ++dmin) {
            run_kleene("Odd-Order Gen Delta<=6 Single-Non-Sink-s1 dmin=" + to_string(dmin),
                       {6, 0, false, true, dmin}, 6);
        }
    }
    if (mode == "odd_gen_d7" || mode == "all") {
        run_kleene("TARGET 2.1: Odd-Order SF GENERAL Delta<=7 (ARBITRARY DIGONS)",
                   {7, 0, false, false, 1}, -1, true);
    }
    if (mode == "even_d8") {
        run_kleene("TARGET 2.2a: Even-Order Oriented Delta<=8 (d<=6 probe)",
                   {8, 1, true, false, 1}, 6);
        run_kleene("TARGET 2.2c: Even-Order GENERAL Delta<=8 (d<=6 probe)",
                   {8, 1, false, false, 1}, 6);
    }
    if (mode == "even_d8_d7") {
        run_kleene("TARGET 2.2b: Even-Order Oriented Delta<=8 (d<=7 probe)",
                   {8, 1, true, false, 1}, 7);
    }
    if (mode == "even_d8_gen_d7") {
        run_kleene("TARGET 2.2d: Even-Order GENERAL Delta<=8 (d<=7 probe)",
                   {8, 1, false, false, 1}, 7);
    }
    if (mode == "even_d8_gen_d6") {
        run_kleene("TARGET 2.2c: Even-Order GENERAL Delta<=8 (d<=6 probe)",
                   {8, 1, false, false, 1}, 6);
    }
    if (mode == "d7_sink") {
        for (int dmin = 1; dmin <= 7; ++dmin) {
            run_kleene("BONUS: Odd-Order Gen Delta<=7 Single-Non-Sink-s1 dmin=" + to_string(dmin),
                       {7, 0, false, true, dmin}, 7, true);
        }
    }
    if (mode == "d7_sink_1") {
        run_kleene("BONUS: Odd-Order Gen Delta<=7 Single-Non-Sink-s1 (ALL dmin=1..7)",
                   {7, 0, false, true, 1}, 7, true);
    }
    return 0;
}
