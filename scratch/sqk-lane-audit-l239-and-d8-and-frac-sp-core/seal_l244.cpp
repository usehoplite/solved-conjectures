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
    int d; // d^+(w_i)
    int b; // 1[w_i -> v]
    int q; // |N^+(w_i) cap (N^+(v) \ {w_i})|
    int l; // unique S_init(v) children of w_i
    int m; // shared (multi-parent) S_init(v) children of w_i
    int r; // remaining out-neighbors outside N^+[v] U S_init(v)
    int s; // l + m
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
    int min_g = 1000000;
    int min_S = 1000000;
    double elapsed_s = 0.0;
    std::vector<std::vector<Bucket>> sample_survivors;
};

// Generate all valid single-bucket types for a given (d, cfg)
std::vector<Bucket> gen_buckets(int d, const Config& cfg) {
    std::vector<Bucket> out;
    int d_start = cfg.allow_sinks ? 0 : cfg.dmin;
    for (int di = d_start; di <= cfg.Delta; ++di) {
        if (di > 0 && di < cfg.dmin) continue;
        int b_max = (cfg.allow_digons && di > 0) ? 1 : 0;
        for (int b = 0; b <= b_max; ++b) {
            int rem1 = di - b;
            int q_max = std::min(rem1, d - 1);
            for (int q = 0; q <= q_max; ++q) {
                int rem2 = rem1 - q;
                for (int l = 0; l <= rem2; ++l) {
                    for (int m = 0; m <= rem2 - l; ++m) {
                        int r = rem2 - l - m;
                        Bucket bk{di, b, q, l, m, r, l + m, (int)out.size()};
                        out.push_back(bk);
                    }
                }
            }
        }
    }
    return out;
}

// Check if a complete tuple of d buckets has a surviving (S, s_1) witness.
// Returns true if survives, updating out_min_g and out_min_S for this tuple.
bool check_tuple(int d, const Bucket* tup, const Config& cfg, int& out_min_g, int& out_min_S, int g_cap = -1) {
    int L = 0, M = 0, max_m = 0, km = 0;
    int d_vals[8];
    for (int i = 0; i < d; ++i) {
        L += tup[i].l;
        M += tup[i].m;
        if (tup[i].m > max_m) max_m = tup[i].m;
        if (tup[i].m > 0) km++;
        d_vals[i] = tup[i].d;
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
    if (S_lo > S_hi) return false;

    // Compute exact per-bucket lower bound q_lo[i] on |Q_i|
    // Sort d_vals descending for fast topQ(i, q_i)
    int q_lo[8];
    int pos_idx[8], n_pos = 0;
    for (int i = 0; i < d; ++i) {
        int di = tup[i].d;
        if (di == 0) {
            q_lo[i] = 0;
            continue;
        }
        // topQ(i, q_i): sum of q_i largest d_j for j != i
        int topQ = 0;
        if (tup[i].q > 0) {
            int others[8], cnt = 0;
            for (int j = 0; j < d; ++j) if (j != i) others[cnt++] = tup[j].d;
            std::sort(others, others + cnt, std::greater<int>());
            for (int k = 0; k < tup[i].q; ++k) topQ += others[k];
        }
        int val;
        if (tup[i].b == 0) {
            val = cfg.Smin[di] - 1 - topQ - tup[i].r * cfg.Delta;
        } else {
            val = cfg.Smin[di] - (d - 1 - tup[i].q) - topQ - tup[i].r * cfg.Delta;
        }
        q_lo[i] = std::max(0, val);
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

    for (int S = S_lo; S <= S_hi; ++S) {
        int excess_M2 = L + M - S; // = M - |M_2|
        // Compute U_lb(S) from M_2^(I) packing
        int U_lb = 0;
        for (int mask = 1; mask < n_masks; ++mask) {
            int mI = sum_m[mask];
            int ov = (mI <= 1) ? 0 : std::min(excess_M2, mI - 1);
            int cand = sum_q[mask] - cfg.Delta * ov;
            if (cand > U_lb) U_lb = cand;
        }
        // Basic Theorem 3.B / current g(d) check
        int max_gap = S - U_lb;
        if (max_gap < cfg.g[d]) continue;
        if (g_cap >= 0 && max_gap > g_cap) {
            // In witness-search mode for g <= g_cap, we want to know if gap <= g_cap is possible!
            // Actually, gap = S - |U(v)| can be <= max_gap; we need U_lb <= S - req_gap AND
            // for witness check (can gap <= g_cap?), we only need req_gap <= g_cap!
        }

        // Now check if there exists a valid non-sink s_1 in S_init(v)!
        // Need d_1 in [dmin..Delta], c_arc in {0,1}, W_in subset of {0..d-1} with c_arc + |W_in| <= d_1.
        bool s1_ok = false;
        int best_req_gap_for_S = 1000000;

        int full_d_mask = (1 << d) - 1;
        for (int d1 = cfg.dmin; d1 <= cfg.Delta; ++d1) {
            if (cfg.g[d1] < 0) continue; // impossible degree d1
            int gd1 = cfg.g[d1];
            for (int c_arc = 0; c_arc <= 1; ++c_arc) {
                int max_win = std::min(d, d1 - c_arc);
                for (int win_mask = 0; win_mask <= full_d_mask; ++win_mask) {
                    int w_in = __builtin_popcount(win_mask);
                    if (w_in > max_win) continue;
                    // In oriented graphs, s_1's parent w_p cannot be in W_in (no digons w_p <-> s_1)
                    if (!cfg.allow_digons && ((has_s_mask & (~win_mask)) == 0)) continue;

                    int w_out = d1 - c_arc - w_in;
                    // Effective U_lb including Zero-Loss w_out!
                    int U_eff = std::max(U_lb, w_out);
                    if (!cfg.allow_digons && w_out > 0 && win_mask != 0) {
                        // In oriented graphs, no w_j in W_in has w_j -> s_1, so Q_j cap W_out = empty!
                        // Check subset of pos_idx inside win_mask
                        int sub_q = 0, sub_m = 0;
                        for (int p = 0; p < n_pos; ++p) {
                            int idx = pos_idx[p];
                            if ((win_mask >> idx) & 1) {
                                sub_q += q_lo[idx];
                                sub_m += tup[idx].m;
                            }
                        }
                        int ov_sub = (sub_m <= 1) ? 0 : std::min(excess_M2, sub_m - 1);
                        int cand_zl = w_out + sub_q - cfg.Delta * ov_sub;
                        if (cand_zl > U_eff) U_eff = cand_zl;
                    }
                    int max_gap_eff = S - U_eff;
                    if (max_gap_eff < cfg.g[d]) continue;

                    // Compute minimum possible (-c_sv + u_sv) over W_S subset of (~win_mask)
                    int min_neg_csv_plus_usv = 0;
                    if (c_arc == 1) {
                        int rem_mask = full_d_mask ^ win_mask;
                        int n0 = 0, n1 = 0;
                        for (int j = 0; j < d; ++j) {
                            if ((rem_mask >> j) & 1) {
                                if (tup[j].l == 0) n0++;
                                else if (tup[j].l == 1) n1++;
                            }
                        }
                        min_neg_csv_plus_usv = -(n0 + (n1 > 0 ? 1 : 0));
                    }

                    // Upper bound on |S_both|: every s in S_both has N^-(s) <= W_in
                    int sum_l_in = 0, sum_m_in = 0;
                    for (int j = 0; j < d; ++j) {
                        if ((win_mask >> j) & 1) {
                            sum_l_in += tup[j].l;
                            sum_m_in += tup[j].m;
                        }
                    }
                    int S_both_ub = std::min(S - 1, sum_l_in + std::min(S - L, sum_m_in / 2));
                    int case2_thresh = d + cfg.g[d] + gd1 + 2 * w_out + cfg.e - 2;

                    int req_gap = cfg.g[d];
                    if (S_both_ub < case2_thresh) {
                        // NEW Theorem 1.1-Zero applies unconditionally!
                        int thm11z = d + gd1 + 2 + cfg.e + min_neg_csv_plus_usv;
                        if (thm11z > req_gap) req_gap = thm11z;
                    }
                    if (max_gap_eff >= req_gap) {
                        if (g_cap < 0 || req_gap <= g_cap) {
                            s1_ok = true;
                            if (req_gap < best_req_gap_for_S) best_req_gap_for_S = req_gap;
                        }
                    }
                }
            }
        }
        if (s1_ok) {
            any_S = true;
            if (best_req_gap_for_S < tuple_min_g) tuple_min_g = best_req_gap_for_S;
            if (S < tuple_min_S) tuple_min_S = S;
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
PassResult run_pass(int d, const Config& cfg, bool brute, int g_cap = -1, int max_samples = 0) {
    auto t0 = std::chrono::steady_clock::now();
    PassResult res;
    std::vector<Bucket> bks = gen_buckets(d, cfg);
    int B = (int)bks.size();

    // Sort buckets by s descending (for tight suffix max_s bound in BnB!)
    std::sort(bks.begin(), bks.end(), [](const Bucket& a, const Bucket& c) {
        if (a.s != c.s) return a.s > c.s;
        if (a.l != c.l) return a.l > c.l;
        if (a.d != c.d) return a.d > c.d;
        return a.id < c.id;
    });

    // Suffix max of (2*l + m) / 2 -> actually max_2l_plus_m[idx] = max_{j >= idx} (2*l_j + m_j)
    // Since S <= L + floor(M/2) <= floor((2L + M)/2), 2*S <= sum_i (2*l_i + m_i)!
    std::vector<int> suf_max_2lm(B + 1, 0);
    for (int i = B - 1; i >= 0; --i) {
        suf_max_2lm[i] = std::max(suf_max_2lm[i + 1], 2 * bks[i].l + bks[i].m);
    }

    Bucket cur[8];
    int target_2S = 2 * cfg.Smin[d];

    auto dfs = [&](auto&& self, int pos, int start_idx, int cur_2lm) -> void {
        if (pos == d) {
            res.raw_tuples++;
            int tg = 0, tS = 0;
            if (check_tuple(d, cur, cfg, tg, tS, g_cap)) {
                res.survivors++;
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
            if (!brute) {
                // Sound upper bound: 2*S_hi <= cur_2lm + rem * suf_max_2lm[i]
                if (cur_2lm + rem * suf_max_2lm[i] < target_2S) {
                    res.pruned_nodes++;
                    break; // since suf_max_2lm is non-increasing, all later i also fail!
                }
            }
            cur[pos] = bks[i];
            self(self, pos + 1, i, cur_2lm + 2 * bks[i].l + bks[i].m);
        }
    };

    dfs(dfs, 0, 0, 0);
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
        // First try to close or lift d = dmin, then higher degrees if stuck
        for (int d = cfg.dmin; d <= max_d_to_close; ++d) {
            if (cfg.g[d] < 0) continue;
            // If d == Delta and d >= 7, first do a fast witness check g_cap = cfg.g[d] if Delta==7 & e==0
            if (d == 7 && Delta == 7 && e == 0 && cfg.g[7] == 9) {
                PassResult wr = run_pass(7, cfg, false, 9, 0);
                printf("  [Iter %d] d=7 witness check (g<=9): raw=%lld pruned=%lld surv=%lld (%.3fs)\n",
                       iter, wr.raw_tuples, wr.pruned_nodes, wr.survivors, wr.elapsed_s);
                if (wr.survivors == 0) {
                    cfg.g[7] = 10;
                    cfg.Smin[7] = std::max(cfg.Smin[7], 10);
                    changed = true;
                    break;
                }
            }
            int want_samples = (print_d4_samples && d == 4 && iter <= 3) ? 15 : 0;
            PassResult r = run_pass(d, cfg, false, -1, want_samples);
            printf("  [Iter %d] dmin=%d d=%d (g=%d,S=%d): raw=%lld pruned=%lld surv=%lld -> new_g=%d new_S=%d (%.3fs)\n",
                   iter, cfg.dmin, d, cfg.g[d], cfg.Smin[d],
                   r.raw_tuples, r.pruned_nodes, r.survivors, r.min_g, r.min_S, r.elapsed_s);
            if (want_samples > 0 && r.survivors > 0 && r.survivors <= 20) {
                for (size_t si = 0; si < r.sample_survivors.size(); ++si) {
                    printf("    survivor #%zu: ", si + 1);
                    for (const auto& bk : r.sample_survivors[si]) {
                        printf("(d=%d,b=%d,q=%d,l=%d,m=%d,r=%d) ", bk.d, bk.b, bk.q, bk.l, bk.m, bk.r);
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
                    // If we lifted d == dmin, restart to propagate; else continue lifting
                    if (d == cfg.dmin) break;
                }
            }
        }
        if (!changed) break;
        if (iter >= 60) break;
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
            PassResult rf = run_pass(tc.d, cfg, false);
            PassResult rb = run_pass(tc.d, cfg, true);
            bool ok = (rf.survivors == rb.survivors && rf.min_g == rb.min_g && rf.min_S == rb.min_S);
            printf("  %s: fast=(surv=%lld,g=%d,S=%d) brute=(surv=%lld,g=%d,S=%d) -> %s\n",
                   tc.name, rf.survivors, rf.min_g, rf.min_S,
                   rb.survivors, rb.min_g, rb.min_S, ok ? "EXACT MATCH" : "MISMATCH!");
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
