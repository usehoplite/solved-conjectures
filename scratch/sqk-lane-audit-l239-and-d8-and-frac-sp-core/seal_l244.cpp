#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

// Exact-integer Coupled (g, S_min) Kleene BnB solver with Theorem 1.1-Zero.
// Supports:
//   - Even (e=1) or Odd (e=0) order
//   - Oriented (allow_digons=false) or General with arbitrary digons (allow_digons=true)
//   - Sink-free (allow_sinks=false) or Single-Non-Sink-s1 Sink Dichotomy (allow_sinks=true)
//   - Delta <= 8

struct Bucket {
    int l; // unique S_init(v) children of w_i
    int m; // shared (multi-parent) S_init(v) children of w_i
    int s; // l + m
    int q_lo; // sound lower bound on |Q_i| = min over valid d_i >= s of max(0, Smin[d_i]-1-(d_i-s)*Delta)
    int id;
};

struct Config {
    int Delta;
    int e; // 1 = even, 0 = odd
    bool allow_digons;
    bool allow_sinks;
    int dmin; // minimum positive out-degree of non-sinks
    int g[10];     // current lower bound on |S_init(u)| - |U(u)| for d^+(u) = k
    int Smin[10];  // current lower bound on |S_init(u)| for d^+(u) = k
};

struct PassResult {
    long long raw_tuples = 0;
    long long pruned_nodes = 0;
    long long survivors = 0;
    bool aborted = false;
    int min_g = 1000000;
    int min_S = 1000000;
    double elapsed_s = 0.0;
    std::vector<std::vector<Bucket>> sample_survivors;
};

// Generate all valid single-bucket types for a given (d, cfg)
std::vector<Bucket> gen_buckets(int d, const Config& cfg) {
    std::vector<Bucket> out;
    (void)d;
    for (int l = 0; l <= cfg.Delta; ++l) {
        for (int m = 0; m <= cfg.Delta - l; ++m) {
            int s = l + m;
            int best_qlo = 1000000;
            bool any_di = false;
            if (cfg.allow_sinks && s == 0) {
                any_di = true;
                best_qlo = 0;
            }
            for (int di = std::max(cfg.dmin, s); di <= cfg.Delta; ++di) {
                if (cfg.g[di] < 0) continue;
                any_di = true;
                int ti = di - s;
                // Sound for BOTH b_i=0 (Smin[di]-1-ti*Delta) and b_i=1 (Smin[di]-(d-1)-(ti-1)*Delta >= Smin[di]-1-ti*Delta since d<=Delta)
                int ql = std::max(0, cfg.Smin[di] - 1 - ti * cfg.Delta);
                if (ql < best_qlo) best_qlo = ql;
            }
            if (!any_di) continue;
            Bucket bk{l, m, s, best_qlo, (int)out.size()};
            out.push_back(bk);
        }
    }
    return out;
}

// Check if a complete tuple of d buckets has a surviving (S, s_1) witness.
// Returns true if survives, updating out_min_g and out_min_S for this tuple.
bool check_tuple(int d, const Bucket* tup, const Config& cfg, int& out_min_g, int& out_min_S, int g_cap = -1, int S_cap = -1) {
    int L = 0, M = 0, max_m = 0, km = 0;
    for (int i = 0; i < d; ++i) {
        L += tup[i].l;
        M += tup[i].m;
        if (tup[i].m > max_m) max_m = tup[i].m;
        if (tup[i].m > 0) km++;
    }
    int M2_lo = 0, M2_hi = 0;
    if (M > 0) {
        if (km < 2) return false; // multi-parent requires >= 2 buckets with m_i > 0
        M2_lo = std::max(max_m, (M + km - 1) / km);
        M2_hi = M / 2;
        if (M2_lo > M2_hi) return false;
    }
    int S_lo = std::max(L + M2_lo, cfg.Smin[d]);
    int S_hi = L + M2_hi;
    if (S_cap >= 0 && S_hi > S_cap) S_hi = S_cap;
    if (S_lo > S_hi) return false;

    int q_lo[8];
    int pos_idx[8], n_pos = 0;
    for (int i = 0; i < d; ++i) {
        q_lo[i] = tup[i].q_lo;
        if (q_lo[i] > 0) pos_idx[n_pos++] = i;
    }

    // Precompute subset sums of q_lo and m_i over pos_idx (2^{n_pos} <= 256)
    int n_masks = 1 << n_pos;
    int sum_q[256], sum_m[256];
    sum_q[0] = 0; sum_m[0] = 0;
    for (int mask = 1; mask < n_masks; ++mask) {
        int lsb = __builtin_ctz(mask);
        int prev = mask ^ (1 << lsb);
        int idx = pos_idx[lsb];
        sum_q[mask] = sum_q[prev] + q_lo[idx];
        sum_m[mask] = sum_m[prev] + tup[idx].m;
    }

    bool any_S = false;
    int tuple_min_g = 1000000;
    int tuple_min_S = 1000000;

    // Precompute bitmask of buckets with s_i > 0
    int has_s_mask = 0;
    for (int i = 0; i < d; ++i) if (tup[i].s > 0) has_s_mask |= (1 << i);
    if (has_s_mask == 0) return false;

    // Fast pre-check: check if ANY S in [S_lo, S_hi] passes basic S - U_lb(S) >= cfg.g[d]
    int U_lb_arr[64];
    bool any_basic = false;
    for (int S = S_lo; S <= S_hi; ++S) {
        int excess_M2 = L + M - S;
        int U_lb = 0;
        for (int mask = 1; mask < n_masks; ++mask) {
            int mI = sum_m[mask];
            int ov = (mI <= 1) ? 0 : std::min(excess_M2, mI - 1);
            int cand = sum_q[mask] - cfg.Delta * ov;
            if (cand > U_lb) U_lb = cand;
        }
        U_lb_arr[S - S_lo] = U_lb;
        if (S - U_lb >= cfg.g[d]) any_basic = true;
    }
    if (!any_basic) return false;

    // Precompute per-win_mask stats using O(1) DP over bitmasks!
    int full_d_mask = (1 << d) - 1;
    int wm_pop[256], wm_sum_l[256], wm_sum_m[256], wm_sub_q[256], wm_sub_m[256];
    int wm_min_neg[256];
    wm_pop[0] = wm_sum_l[0] = wm_sum_m[0] = wm_sub_q[0] = wm_sub_m[0] = 0;
    wm_min_neg[0] = 1; // sentinel: not computed yet
    for (int win_mask = 1; win_mask <= full_d_mask; ++win_mask) {
        int lsb = __builtin_ctz(win_mask);
        int prev = win_mask ^ (1 << lsb);
        wm_pop[win_mask] = wm_pop[prev] + 1;
        wm_sum_l[win_mask] = wm_sum_l[prev] + tup[lsb].l;
        wm_sum_m[win_mask] = wm_sum_m[prev] + tup[lsb].m;
        wm_sub_q[win_mask] = wm_sub_q[prev] + q_lo[lsb];
        wm_sub_m[win_mask] = wm_sub_m[prev] + (q_lo[lsb] > 0 ? tup[lsb].m : 0);
        wm_min_neg[win_mask] = 1;
    }
    auto get_min_neg = [&](int win_mask) -> int {
        if (wm_min_neg[win_mask] <= 0) return wm_min_neg[win_mask];
        int rem_mask = full_d_mask ^ win_mask;
        int mneg = 0;
        // Only caps equal to 0, 1, or tup[j].s for j in rem_mask with l_j == 0 matter!
        int n0_0 = 0, n1_1 = 0;
        for (int j = 0; j < d; ++j) {
            if ((rem_mask >> j) & 1) {
                if (tup[j].s == 0) n0_0++;
                else if (tup[j].s == 1) n1_1++;
            }
        }
        // cap = 0 -> -n0_0; cap = 1 -> -(n0_0 + count(l==0,s==1) + (count(l==1,s==1)>0))
        int n0_le1 = n0_0, has_l1_le1 = 0;
        for (int j = 0; j < d; ++j) {
            if (((rem_mask >> j) & 1) && tup[j].s == 1) {
                if (tup[j].l == 0) n0_le1++;
                else has_l1_le1 = 1;
            }
        }
        mneg = std::min(mneg, -(n0_le1 + has_l1_le1));
        // Check larger caps only if any j has l_j == 0 and s_j >= 2
        for (int j = 0; j < d; ++j) {
            if (((rem_mask >> j) & 1) && tup[j].l == 0 && tup[j].s >= 2) {
                int cap = tup[j].s;
                int cnt0 = 0, has1 = 0;
                for (int k = 0; k < d; ++k) {
                    if (((rem_mask >> k) & 1) && tup[k].s <= cap) {
                        if (tup[k].l == 0) cnt0++;
                        else if (tup[k].l == 1) has1 = 1;
                    }
                }
                int val = -(cnt0 + has1) + (cap - 1);
                if (val < mneg) mneg = val;
            }
        }
        wm_min_neg[win_mask] = mneg;
        return mneg;
    };

    // Sort valid d1 values by g[d1] ascending for fast early-exit
    int d1_order[10], n_d1 = 0;
    for (int d1 = cfg.dmin; d1 <= cfg.Delta; ++d1) {
        if (cfg.g[d1] >= 0) d1_order[n_d1++] = d1;
    }
    std::sort(d1_order, d1_order + n_d1, [&](int a, int b) {
        if (cfg.g[a] != cfg.g[b]) return cfg.g[a] < cfg.g[b];
        return a < b;
    });

    for (int S = S_lo; S <= S_hi; ++S) {
        int excess_M2 = L + M - S; // = M - |M_2|
        int U_lb = U_lb_arr[S - S_lo];
        int max_gap = S - U_lb;
        if (max_gap < cfg.g[d]) continue;

        bool s1_ok = false;
        int best_req_gap_for_S = 1000000;

        for (int di_idx = 0; di_idx < n_d1; ++di_idx) {
            int d1 = d1_order[di_idx];
            int gd1 = cfg.g[d1];
            for (int c_arc = 0; c_arc <= 1; ++c_arc) {
                int max_win = std::min(d, d1 - c_arc);
                // Exact O(1) fast path for allow_digons && c_arc == 0:
                // Theorem 1.1-Zero holds unconditionally in BOTH Case A (|S_both| < thresh)
                // and Case B (|S_both| >= thresh, where Thm 1.1++ alone gives +|S_both|-w_out > 0).
                if (cfg.allow_digons && c_arc == 0) {
                    int w_out_min = std::max(0, d1 - d);
                    int U_eff = std::max(U_lb, w_out_min);
                    int max_gap_eff = S - U_eff;
                    int thm11z = d + gd1 + 2 + cfg.e;
                    int req_gap = std::max(cfg.g[d], thm11z);
                    int req_S = thm11z + w_out_min;
                    if (max_gap_eff >= req_gap && S >= req_S && (g_cap < 0 || req_gap <= g_cap)) {
                        s1_ok = true;
                        if (req_gap < best_req_gap_for_S) best_req_gap_for_S = req_gap;
                    }
                    if (s1_ok && (best_req_gap_for_S == cfg.g[d] || g_cap >= 0)) break;
                    continue;
                }
                for (int win_mask = 0; win_mask <= full_d_mask; ++win_mask) {
                    int w_in = wm_pop[win_mask];
                    if (w_in > max_win) continue;
                    if (!cfg.allow_digons && ((has_s_mask & (~win_mask)) == 0)) continue;

                    int w_out = d1 - c_arc - w_in;
                    int U_eff = std::max(U_lb, w_out);
                    if (!cfg.allow_digons && w_out > 0 && win_mask != 0) {
                        int sub_m = wm_sub_m[win_mask];
                        int ov_sub = (sub_m <= 1) ? 0 : std::min(excess_M2, sub_m - 1);
                        int cand_zl = w_out + wm_sub_q[win_mask] - cfg.Delta * ov_sub;
                        if (cand_zl > U_eff) U_eff = cand_zl;
                    }
                    int max_gap_eff = S - U_eff;
                    if (max_gap_eff < cfg.g[d]) continue;

                    int min_neg_csv_plus_usv = (c_arc == 1) ? get_min_neg(win_mask) : 0;
                    int thm11z = d + gd1 + 2 + cfg.e + min_neg_csv_plus_usv;
                    int req_gap_A = std::max(cfg.g[d], thm11z);
                    int req_S_A = thm11z + w_out;
                    if (max_gap_eff >= req_gap_A && S >= req_S_A) {
                        if (g_cap < 0 || req_gap_A <= g_cap) {
                            s1_ok = true;
                            if (req_gap_A < best_req_gap_for_S) best_req_gap_for_S = req_gap_A;
                        }
                    }
                    if (s1_ok && (best_req_gap_for_S == cfg.g[d] || g_cap >= 0)) break;
                }
                if (s1_ok && (best_req_gap_for_S == cfg.g[d] || g_cap >= 0)) break;
            }
            if (s1_ok && (best_req_gap_for_S == cfg.g[d] || g_cap >= 0)) break;
        }
        if (s1_ok) {
            any_S = true;
            if (best_req_gap_for_S < tuple_min_g) tuple_min_g = best_req_gap_for_S;
            if (S < tuple_min_S) tuple_min_S = S;
            if (g_cap >= 0 || S_cap >= 0) { out_min_g = tuple_min_g; out_min_S = tuple_min_S; return true; }
            if (tuple_min_g == cfg.g[d] && tuple_min_S == S_lo) break;
        }
    }

    if (any_S) {
        out_min_g = tuple_min_g;
        out_min_S = tuple_min_S;
    }
    return any_S;
}

// Run one pass for degree d: brute=true enumerates ALL nondecreasing tuples without pruning;
// brute=false uses sound branch-and-bound pruning on max possible S_hi.
PassResult run_pass(int d, const Config& cfg, bool brute, int g_cap = -1, int max_samples = 0, int S_cap = -1, bool stop_on_first = false, long long max_raw = -1) {
    auto t0 = std::chrono::steady_clock::now();
    PassResult res;
    std::vector<Bucket> bks = gen_buckets(d, cfg);
    int B = (int)bks.size();

    // Sort buckets by s descending (for tight suffix max_s bound in BnB!)
    std::sort(bks.begin(), bks.end(), [](const Bucket& a, const Bucket& c) {
        if (2 * a.l + a.m != 2 * c.l + c.m) return (2 * a.l + a.m) > (2 * c.l + c.m);
        if (a.l != c.l) return a.l > c.l;
        return a.id < c.id;
    });
    // Recompute suffix max of (2*l + m) for the chosen sort order (valid for ANY order!)
    std::vector<int> suf_max_2lm(B + 1, 0);
    for (int i = B - 1; i >= 0; --i) {
        suf_max_2lm[i] = std::max(suf_max_2lm[i + 1], 2 * bks[i].l + bks[i].m);
    }

    Bucket cur[8];
    int target_2S = 2 * cfg.Smin[d];
    bool found_any = false;

    auto dfs = [&](auto&& self, int pos, int start_idx, int cur_2lm, int cur_L, int cur_M, int cur_max_m) -> void {
        if ((stop_on_first && found_any) || res.aborted) return;
        if (pos == d) {
            if (max_raw > 0 && res.raw_tuples >= max_raw) { res.aborted = true; return; }
            res.raw_tuples++;
            int tg = 0, tS = 0;
            if (check_tuple(d, cur, cfg, tg, tS, g_cap, S_cap)) {
                res.survivors++;
                found_any = true;
                if (tg < res.min_g) res.min_g = tg;
                if (tS < res.min_S) res.min_S = tS;
                if ((int)res.sample_survivors.size() < max_samples) {
                    res.sample_survivors.emplace_back(cur, cur + d);
                }
            }
            return;
        }
        int rem = d - pos;
        for (int i = start_idx; i < B; ++i) {
            if ((stop_on_first && found_any) || res.aborted) return;
            if (!brute) {
                // Sound upper bound: 2*S_hi <= cur_2lm + rem * suf_max_2lm[i]
                if (cur_2lm + rem * suf_max_2lm[i] < target_2S) {
                    res.pruned_nodes++;
                    break;
                }
            }
            int nL = cur_L + bks[i].l;
            int nM = cur_M + bks[i].m;
            int nMaxM = std::max(cur_max_m, bks[i].m);
            if (!brute && S_cap >= 0) {
                // Sound lower bound: S >= L + max(max_m, ceil(M / d))
                int S_lb_now = nL + std::max(nMaxM, (nM + d - 1) / d);
                if (S_lb_now > S_cap) {
                    res.pruned_nodes++;
                    continue;
                }
            }
            cur[pos] = bks[i];
            self(self, pos + 1, i, cur_2lm + 2 * bks[i].l + bks[i].m, nL, nM, nMaxM);
        }
    };

    dfs(dfs, 0, 0, 0, 0, 0, 0);
    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_s = std::chrono::duration<double>(t1 - t0).count();
    if (res.survivors == 0) { res.min_g = -1; res.min_S = -1; }
    return res;
}

void init_cfg(Config& cfg, int Delta, int e, bool allow_digons, bool allow_sinks, int dmin) {
    cfg.Delta = Delta;
    cfg.e = e;
    cfg.allow_digons = allow_digons;
    cfg.allow_sinks = allow_sinks;
    cfg.dmin = dmin;
    for (int k = 0; k <= 9; ++k) {
        if (k < dmin || k > Delta) {
            cfg.g[k] = -1;
            cfg.Smin[k] = -1;
        } else {
            cfg.g[k] = k + 2 + e;
            cfg.Smin[k] = k + 2 + e;
        }
    }
}

void run_kleene(const char* label, int Delta, int e, bool allow_digons, bool allow_sinks,
                int max_d_to_close = -1, bool print_d4_samples = false) {
    if (max_d_to_close < 0) max_d_to_close = Delta;
    printf("=== %s (Delta=%d, e=%d, digons=%d, sinks=%d) ===\n",
           label, Delta, e, (int)allow_digons, (int)allow_sinks);
    Config cfg;
    init_cfg(cfg, Delta, e, allow_digons, allow_sinks, 1);

    // Gauss-Seidel / Simultaneous Kleene over d = dmin..max_d_to_close
    int iter = 0;
    while (cfg.dmin <= max_d_to_close) {
        iter++;
        bool changed = false;
        // Fast S_min lifting pass for d = max(cfg.dmin, 5)..Delta (with 0.5s guard per degree)
        // Analytic O(1) lift: Smin[d] >= min_{d1} g(d1) + 3 + e (since c_sv <= d-1)
        {
            int gmin = 1000000;
            for (int k = cfg.dmin; k <= Delta; ++k) if (cfg.g[k] >= 0 && cfg.g[k] < gmin) gmin = cfg.g[k];
            for (int k = cfg.dmin; k <= Delta; ++k) {
                if (cfg.g[k] >= 0 && gmin + 3 + cfg.e > cfg.Smin[k]) {
                    cfg.Smin[k] = gmin + 3 + cfg.e;
                    changed = true;
                }
            }
        }
        int fast_hi = std::min(Delta, 6);
        for (int d = std::max(cfg.dmin, 5); d <= fast_hi; ++d) {
            if (cfg.g[d] < 0) continue;
            while (cfg.Smin[d] <= d * Delta) {
                PassResult sr = run_pass(d, cfg, false, -1, 0, cfg.Smin[d], true, 500000);
                if (!sr.aborted && sr.survivors == 0) {
                    cfg.Smin[d]++;
                    changed = true;
                } else {
                    break;
                }
            }
        }
        if (changed) {
            printf("  [Iter %d] Fast S_min lift: ", iter);
            for (int k = cfg.dmin; k <= Delta; ++k) printf("d=%d:(g=%d,S=%d) ", k, cfg.g[k], cfg.Smin[k]);
            printf("\n");
            fflush(stdout);
        }
        for (int d = cfg.dmin; d <= max_d_to_close; ++d) {
            if (cfg.g[d] < 0) continue;
            if (d >= 6 && cfg.dmin < d) {
                PassResult wr = run_pass(d, cfg, false, cfg.g[d], 0, -1, true, 500000);
                if (!wr.aborted && wr.survivors == 0) {
                    cfg.g[d]++;
                    cfg.Smin[d] = std::max(cfg.Smin[d], cfg.g[d]);
                    printf("  [Iter %d] d=%d witness lift -> g(%d)>=%d (%.3fs)\n", iter, d, d, cfg.g[d], wr.elapsed_s);
                    fflush(stdout);
                    changed = true;
                    break;
                }
                continue;
            }
            int want_samples = (print_d4_samples && d == 4 && iter <= 3) ? 15 : 0;
            PassResult r = run_pass(d, cfg, false, -1, want_samples);
            printf("  [Iter %d] dmin=%d d=%d (g=%d,S=%d): raw=%lld pruned=%lld surv=%lld -> new_g=%d new_S=%d (%.3fs)\n",
                   iter, cfg.dmin, d, cfg.g[d], cfg.Smin[d],
                   r.raw_tuples, r.pruned_nodes, r.survivors, r.min_g, r.min_S, r.elapsed_s);
            fflush(stdout);
            if (want_samples > 0 && r.survivors > 0 && r.survivors <= 20) {
                for (size_t si = 0; si < r.sample_survivors.size(); ++si) {
                    printf("    survivor #%zu: ", si + 1);
                    for (const auto& bk : r.sample_survivors[si]) {
                        printf("(l=%d,m=%d,qlo=%d) ", bk.l, bk.m, bk.q_lo);
                    }
                    printf("\n");
                }
            }
            if (r.survivors == 0) {
                cfg.g[d] = -1;
                cfg.Smin[d] = -1;
                while (cfg.dmin <= Delta && cfg.g[cfg.dmin] < 0) cfg.dmin++;
                changed = true;
                break; // restart from new dmin (Gauss-Seidel)
            } else {
                if (r.min_g > cfg.g[d] || r.min_S > cfg.Smin[d]) {
                    cfg.g[d] = std::max(cfg.g[d], r.min_g);
                    cfg.Smin[d] = std::max(cfg.Smin[d], r.min_S);
                    changed = true;
                    break; // propagate immediately to smallest open d!
                }
            }
        }
        // If fast pass stalled, run exact (unlimited) S_min & g witness lifts on d >= 6!
        if (!changed) {
            for (int d = std::max(cfg.dmin, 6); d <= Delta && !changed; ++d) {
                if (cfg.g[d] < 0) continue;
                PassResult wr = run_pass(d, cfg, false, cfg.g[d], 0, -1, true, -1);
                if (wr.survivors == 0) {
                    cfg.g[d]++;
                    cfg.Smin[d] = std::max(cfg.Smin[d], cfg.g[d]);
                    printf("  [Iter %d] EXACT witness lift d=%d -> g(%d)>=%d (raw=%lld, %.3fs)\n",
                           iter, d, d, cfg.g[d], wr.raw_tuples, wr.elapsed_s);
                    fflush(stdout);
                    changed = true;
                    break;
                }
                PassResult sr = run_pass(d, cfg, false, -1, 0, cfg.Smin[d], true, -1);
                if (sr.survivors == 0) {
                    cfg.Smin[d]++;
                    printf("  [Iter %d] EXACT S_min lift d=%d -> S(%d)>=%d (raw=%lld, %.3fs)\n",
                           iter, d, d, cfg.Smin[d], sr.raw_tuples, sr.elapsed_s);
                    fflush(stdout);
                    changed = true;
                    break;
                }
                PassResult r = run_pass(d, cfg, false, -1, 0, -1, false, -1);
                printf("  [Iter %d] FULL d=%d (g=%d,S=%d): raw=%lld pruned=%lld surv=%lld -> new_g=%d new_S=%d (%.3fs)\n",
                       iter, d, cfg.g[d], cfg.Smin[d],
                       r.raw_tuples, r.pruned_nodes, r.survivors, r.min_g, r.min_S, r.elapsed_s);
                fflush(stdout);
                if (r.survivors == 0) {
                    cfg.g[d] = -1; cfg.Smin[d] = -1;
                    while (cfg.dmin <= Delta && cfg.g[cfg.dmin] < 0) cfg.dmin++;
                    changed = true;
                    break;
                } else if (r.min_g > cfg.g[d] || r.min_S > cfg.Smin[d]) {
                    cfg.g[d] = std::max(cfg.g[d], r.min_g);
                    cfg.Smin[d] = std::max(cfg.Smin[d], r.min_S);
                    changed = true;
                    break;
                }
            }
        }
        if (!changed) break;
        if (iter >= 120) break;
    }
    if (cfg.dmin > max_d_to_close) {
        printf("  >>> SEALED ALL d=1..%d -> 0! <<<\n\n", max_d_to_close);
    } else {
        printf("  >>> STOPPED at dmin=%d (delta^+ >= %d). Current g: ", cfg.dmin, cfg.dmin);
        for (int k = cfg.dmin; k <= Delta; ++k) printf("g(%d)=%d/S=%d ", k, cfg.g[k], cfg.Smin[k]);
        printf("<<<\n\n");
    }
}

int main(int argc, char** argv) {
    std::string mode = (argc > 1) ? argv[1] : "all";

    if (mode == "diff" || mode == "all") {
        printf("=== DIFFERENTIAL PRUNING SOUNDNESS TEST (Unpruned Brute vs Fast BnB) ===\n");
        struct TestCase { const char* name; int Delta, e; bool dig, snk; int d, dmin; };
        TestCase cases[] = {
            {"Even Ori D<=7 d=3 dmin=2", 7, 1, false, false, 3, 2},
            {"Even Gen D<=7 d=3 dmin=2", 7, 1, true,  false, 3, 2},
            {"Odd SF Gen D<=7 d=3 dmin=2", 7, 0, true, false, 3, 2},
            {"Odd Sink Gen D<=7 d=3 dmin=2", 7, 0, true, true, 3, 2},
            {"Even Ori D<=8 d=3 dmin=2", 8, 1, false, false, 3, 2},
            {"Even Gen D<=8 d=3 dmin=3", 8, 1, true,  false, 3, 3},
        };
        bool all_ok = true;
        for (auto& tc : cases) {
            Config cfg;
            init_cfg(cfg, tc.Delta, tc.e, tc.dig, tc.snk, tc.dmin);
            PassResult rf = run_pass(tc.d, cfg, false, -1, 3);
            PassResult rb = run_pass(tc.d, cfg, true);
            bool ok = (rf.survivors == rb.survivors && rf.min_g == rb.min_g && rf.min_S == rb.min_S);
            printf("  %s: fast=(surv=%lld,g=%d,S=%d) brute=(surv=%lld,g=%d,S=%d) -> %s\n",
                   tc.name, rf.survivors, rf.min_g, rf.min_S,
                   rb.survivors, rb.min_g, rb.min_S, ok ? "EXACT MATCH" : "MISMATCH!");
            fflush(stdout);
            if (!ok) all_ok = false;
        }
        if (!all_ok) return 1;
        printf("ALL DIFFERENTIAL PRUNING SOUNDNESS CHECKS PASSED!\n\n");
    }

    if (mode == "odd_sf_d7" || mode == "all") {
        run_kleene("Odd-Order Sink-Free GENERAL Delta^+ <= 7 (Arbitrary Digons)", 7, 0, true, false, 7);
    }
    if (mode == "odd_sink_d7" || mode == "all") {
        run_kleene("Odd-Order GENERAL Delta^+ <= 7 Single-Non-Sink-s1 Sink Dichotomy", 7, 0, true, true, 7);
    }
    if (mode == "even_ori_d8" || mode == "all") {
        run_kleene("Even-Order ORIENTED Delta^+ <= 8 (d=1..6)", 8, 1, false, false, 6, true);
    }
    if (mode == "even_gen_d8" || mode == "all") {
        run_kleene("Even-Order GENERAL Delta^+ <= 8 (d=1..6)", 8, 1, true, false, 6, true);
    }
    return 0;
}
