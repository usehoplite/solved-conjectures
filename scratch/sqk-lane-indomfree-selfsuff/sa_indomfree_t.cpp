#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <random>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct Digraph {
    int n = 0;
    u32 out[32] = {};
    u32 in[32] = {};

    void clear(int n_) {
        n = n_;
        for (int i = 0; i < 32; ++i) out[i] = in[i] = 0;
    }
    inline void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    inline void rem_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    inline bool has_arc(int u, int v) const {
        return (out[u] >> v) & 1u;
    }
    inline u32 all_mask() const {
        return (n == 32) ? ~0u : ((1u << n) - 1u);
    }
    // Strong (closed) in-domination: u -> v and N^-(u) \subseteq N^-(v)
    bool is_indom_free() const {
        for (int u = 0; u < n; ++u) {
            u32 ou = out[u];
            u32 iu = in[u];
            while (ou) {
                int v = __builtin_ctz(ou);
                ou &= ou - 1;
                if ((iu & ~in[v]) == 0) return false;
            }
        }
        return true;
    }
    // Weak (open) in-domination: u != v and N^-(u) \subseteq N^-(v)
    bool is_weak_indom_free() const {
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if (u == v) continue;
                if ((in[u] & ~in[v]) == 0) return false;
            }
        }
        return true;
    }
    bool is_source_free() const {
        for (int v = 0; v < n; ++v) if (in[v] == 0) return false;
        return true;
    }
    bool is_alpha_le_2() const {
        u32 sym[32];
        for (int i = 0; i < n; ++i) sym[i] = out[i] | in[i] | (1u << i);
        for (int a = 0; a < n; ++a) {
            u32 na = (~sym[a]) & all_mask();
            na &= ~((1u << (a + 1)) - 1u);
            while (na) {
                int b = __builtin_ctz(na);
                na &= na - 1;
                u32 nab = (~(sym[a] | sym[b])) & all_mask();
                nab &= ~((1u << (b + 1)) - 1u);
                if (nab) return false;
            }
        }
        return true;
    }
    u32 n_plus_closed(u32 S) const {
        u32 res = S;
        while (S) {
            int u = __builtin_ctz(S);
            S &= S - 1;
            res |= out[u];
        }
        return res;
    }
    u32 n_plus2_closed(u32 S) const {
        u32 p1 = n_plus_closed(S);
        return n_plus_closed(p1);
    }
    u32 blockers(int x) const {
        u32 p2 = n_plus2_closed(1u << x);
        return in[x] & ~p2;
    }
    u32 non_neighbors(int x) const {
        return all_mask() & ~(out[x] | in[x] | (1u << x));
    }
};

void enumerate_qks(const Digraph& D, std::vector<u32>& qks) {
    qks.clear();
    int n = D.n;
    u32 full = D.all_mask();
    u32 sym[32];
    for (int i = 0; i < n; ++i) sym[i] = D.out[i] | D.in[i] | (1u << i);

    auto dfs = [&](auto&& self, u32 cur, u32 avail, u32 dom2) -> void {
        if (dom2 == full) {
            qks.push_back(cur);
        }
        if (avail == 0) return;
        while (avail) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            u32 ncur = cur | (1u << v);
            u32 navail = avail & ~sym[v];
            u32 ndom2 = dom2 | (1u << v) | D.out[v];
            u32 ov = D.out[v];
            while (ov) {
                int w = __builtin_ctz(ov);
                ov &= ov - 1;
                ndom2 |= D.out[w];
            }
            self(self, ncur, navail, ndom2);
        }
    };
    dfs(dfs, 0u, full, 0u);
}

double solve_game_val(const std::vector<u32>& cov_masks, u32 target_mask) {
    if (target_mask == 0) return 1.0;
    if (cov_masks.empty()) return 0.0;

    std::vector<int> rows;
    u32 tm = target_mask;
    while (tm) {
        rows.push_back(__builtin_ctz(tm));
        tm &= tm - 1;
    }
    int m = (int)rows.size();

    std::vector<u32> cols;
    cols.reserve(cov_masks.size());
    for (u32 cm : cov_masks) {
        u32 c = cm & target_mask;
        if (c == target_mask) return 1.0;
        if (c != 0) cols.push_back(c);
    }
    if (cols.empty()) return 0.0;
    std::sort(cols.begin(), cols.end());
    cols.erase(std::unique(cols.begin(), cols.end()), cols.end());

    std::vector<u32> nd_cols;
    nd_cols.reserve(cols.size());
    for (size_t i = 0; i < cols.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < cols.size(); ++j) {
            if (i != j && (cols[i] & ~cols[j]) == 0) {
                dom = true;
                break;
            }
        }
        if (!dom) nd_cols.push_back(cols[i]);
    }
    u32 uni = 0;
    for (u32 c : nd_cols) uni |= c;
    if (uni != target_mask) return 0.0;

    int k = (int)nd_cols.size();
    int R = k;
    int C = m;
    std::vector<double> T((R + 1) * (C + 1), 0.0);
    auto at = [&](int r, int c) -> double& { return T[r * (C + 1) + c]; };
    for (int j = 0; j < k; ++j) {
        for (int i = 0; i < m; ++i) {
            if ((nd_cols[j] >> rows[i]) & 1u) at(j, i) = 1.0;
        }
        at(j, C) = 1.0;
    }
    for (int i = 0; i < m; ++i) at(R, i) = -1.0;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int enter = -1;
        for (int c = 0; c < C; ++c) {
            if (at(R, c) < -EPS) { enter = c; break; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_ratio = 1e300;
        for (int r = 0; r < R; ++r) {
            double a = at(r, enter);
            if (a > EPS) {
                double ratio = at(r, C) / a;
                if (ratio < best_ratio - 1e-13) {
                    best_ratio = ratio;
                    leave = r;
                }
            }
        }
        if (leave == -1) return 0.0;
        double piv = at(leave, enter);
        double inv = 1.0 / piv;
        for (int c = 0; c <= C; ++c) {
            if (c != enter) at(leave, c) *= inv;
        }
        at(leave, enter) = inv;
        for (int r = 0; r <= R; ++r) {
            if (r == leave) continue;
            double f = at(r, enter);
            if (std::abs(f) < 1e-15) continue;
            for (int c = 0; c <= C; ++c) {
                if (c != enter) at(r, c) -= f * at(leave, c);
            }
            at(r, enter) = -f * inv;
        }
    }
    double opt = at(R, C);
    if (opt <= EPS) return 1.0;
    return 1.0 / opt;
}

struct EvalResult {
    double min_t1cov = 2.0;
    double min_txplus = 2.0;
    int worst_x = -1;
    int min_q1cov_cnt = 1000000;
    int min_qxplus_cnt = 1000000;
    int max_blockers = 0;
};

EvalResult evaluate_digraph(const Digraph& D, int target_v = -1) {
    std::vector<u32> qks;
    enumerate_qks(D, qks);
    std::vector<u32> qk_np1(qks.size());
    for (size_t i = 0; i < qks.size(); ++i) qk_np1[i] = D.n_plus_closed(qks[i]);

    EvalResult res;
    int lo = (target_v >= 0) ? target_v : 0;
    int hi = (target_v >= 0) ? target_v + 1 : D.n;

    std::vector<u32> cov_1cov, cov_xplus;
    for (int x = lo; x < hi; ++x) {
        u32 npx = D.out[x] | (1u << x);
        u32 mx = D.non_neighbors(x);
        u32 bx = D.blockers(x);
        int bcnt = __builtin_popcount(bx);
        if (bcnt > res.max_blockers) res.max_blockers = bcnt;

        cov_1cov.clear();
        cov_xplus.clear();
        for (size_t i = 0; i < qks.size(); ++i) {
            if ((npx & ~qk_np1[i]) == 0) {
                cov_1cov.push_back(qk_np1[i]);
                if ((qks[i] >> x) & 1u) cov_xplus.push_back(qk_np1[i]);
            }
        }
        if ((int)cov_1cov.size() < res.min_q1cov_cnt) res.min_q1cov_cnt = (int)cov_1cov.size();
        if ((int)cov_xplus.size() < res.min_qxplus_cnt) res.min_qxplus_cnt = (int)cov_xplus.size();

        double v1 = 2.0 * solve_game_val(cov_1cov, mx);
        if (v1 > 2.0) v1 = 2.0;
        double vxp = 2.0 * solve_game_val(cov_xplus, mx);
        if (vxp > 2.0) vxp = 2.0;

        if (v1 < res.min_t1cov) {
            res.min_t1cov = v1;
            res.worst_x = x;
        }
        if (vxp < res.min_txplus) res.min_txplus = vxp;
    }
    return res;
}

void print_digraph(const Digraph& D, const char* label) {
    printf("=== %s (n=%d, indom_free=%d, weak_indom_free=%d, sf=%d, alpha<=2=%d) ===\n",
           label, D.n, D.is_indom_free(), D.is_weak_indom_free(), D.is_source_free(), D.is_alpha_le_2());
    printf("arcs = [");
    bool first = true;
    for (int u = 0; u < D.n; ++u) {
        for (int v = 0; v < D.n; ++v) {
            if (D.has_arc(u, v)) {
                if (!first) printf(", ");
                printf("(%d,%d)", u, v);
                first = false;
            }
        }
    }
    printf("]\n");
}

enum GraphClass {
    CLS_COBIP,
    CLS_ALPHA2,
    CLS_4COL,
    CLS_GENERAL
};

Digraph make_random_indom_free(int n, GraphClass cls, bool allow_digons, bool require_sf, std::mt19937& rng) {
    Digraph D;
    for (int attempt = 0; attempt < 2000; ++attempt) {
        D.clear(n);
        if (cls == CLS_COBIP) {
            int s1 = n / 2;
            std::uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    bool same = (i < s1 && j < s1) || (i >= s1 && j >= s1);
                    if (same) {
                        double r = U(rng);
                        if (allow_digons && r < 0.15) { D.add_arc(i, j); D.add_arc(j, i); }
                        else if (r < 0.575) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    } else {
                        double r = U(rng);
                        if (r < 0.30) D.add_arc(i, j);
                        else if (r < 0.60) D.add_arc(j, i);
                        else if (allow_digons && r < 0.66) { D.add_arc(i, j); D.add_arc(j, i); }
                    }
                }
            }
        } else if (cls == CLS_ALPHA2) {
            std::uniform_real_distribution<double> U(0.0, 1.0);
            u32 non_edge[32] = {};
            std::vector<std::pair<int,int>> pairs;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
            std::shuffle(pairs.begin(), pairs.end(), rng);
            double p_non = 0.35;
            for (auto [i, j] : pairs) {
                if ((non_edge[i] & non_edge[j]) == 0 && U(rng) < p_non) {
                    non_edge[i] |= (1u << j);
                    non_edge[j] |= (1u << i);
                } else {
                    double r = U(rng);
                    if (allow_digons && r < 0.12) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (r < 0.56) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        } else if (cls == CLS_4COL) {
            std::uniform_real_distribution<double> U(0.0, 1.0);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if ((i % 4) == (j % 4)) continue;
                    double r = U(rng);
                    if (r < 0.35) D.add_arc(i, j);
                    else if (r < 0.70) D.add_arc(j, i);
                    else if (allow_digons && r < 0.78) { D.add_arc(i, j); D.add_arc(j, i); }
                }
            }
        } else {
            std::uniform_real_distribution<double> U(0.0, 1.0);
            double p = 0.25 + 0.15 * U(rng);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    double r = U(rng);
                    if (r < p) D.add_arc(i, j);
                    else if (r < 2 * p) D.add_arc(j, i);
                    else if (allow_digons && r < 2 * p + 0.08) { D.add_arc(i, j); D.add_arc(j, i); }
                }
            }
        }
        if (D.is_indom_free() && (!require_sf || D.is_source_free())) return D;
    }
    return D;
}

void run_sa(const char* name, int n, GraphClass cls, bool allow_digons, bool require_sf,
            int restarts, int steps, bool target_v0, uint64_t seed) {
    std::mt19937 rng(seed);
    std::uniform_real_distribution<double> U(0.0, 1.0);

    double best_t1cov = 2.0;
    double best_txplus = 2.0;
    int min_q1cov = 1000000;
    int min_qxplus = 1000000;
    int max_b = 0;
    int total_evals = 0;
    int fail_t1cov = 0;
    int fail_txplus = 0;
    Digraph best_D;
    Digraph best_xp_D;
    bool has_best_D = false;
    bool has_best_xp = false;

    int s1 = n / 2;

    for (int rep = 0; rep < restarts; ++rep) {
        Digraph D = make_random_indom_free(n, cls, allow_digons, require_sf, rng);
        if (!D.is_indom_free() || (require_sf && !D.is_source_free())) continue;

        auto eval_obj = [&](const EvalResult& er) -> double {
            return er.min_t1cov + 0.002 * std::min(er.min_q1cov_cnt, 20) - 0.005 * std::min(er.max_blockers, 5);
        };

        EvalResult cur = evaluate_digraph(D, target_v0 ? 0 : -1);
        double cur_obj = eval_obj(cur);
        total_evals++;

        auto record = [&](const Digraph& G, const EvalResult& er) {
            if (er.min_t1cov < best_t1cov - 1e-9) {
                best_t1cov = er.min_t1cov;
                best_D = G;
                has_best_D = true;
            }
            if (er.min_txplus < best_txplus - 1e-9) {
                best_txplus = er.min_txplus;
                best_xp_D = G;
                has_best_xp = true;
            }
            if (er.min_q1cov_cnt < min_q1cov) min_q1cov = er.min_q1cov_cnt;
            if (er.min_qxplus_cnt < min_qxplus) min_qxplus = er.min_qxplus_cnt;
            if (er.max_blockers > max_b) max_b = er.max_blockers;
            if (er.min_t1cov < 1.0 - 1e-7) fail_t1cov++;
            if (er.min_txplus < 1.0 - 1e-7) fail_txplus++;
        };
        record(D, cur);

        for (int st = 0; st < steps; ++st) {
            double temp = 0.08 * std::pow(0.01, (double)st / steps);
            int u = rng() % n;
            int v = rng() % (n - 1);
            if (v >= u) v++;
            if (u > v) std::swap(u, v);

            if (cls == CLS_4COL && (u % 4) == (v % 4)) continue;

            bool uv = D.has_arc(u, v);
            bool vu = D.has_arc(v, u);
            int cur_state = (uv ? 1 : 0) | (vu ? 2 : 0);

            std::vector<int> allowed;
            bool must_adj = (cls == CLS_COBIP && ((u < s1 && v < s1) || (u >= s1 && v >= s1)));
            if (!must_adj) allowed.push_back(0);
            allowed.push_back(1);
            allowed.push_back(2);
            if (allow_digons) allowed.push_back(3);

            int next_state = allowed[rng() % allowed.size()];
            if (next_state == cur_state) continue;

            D.rem_arc(u, v); D.rem_arc(v, u);
            if (next_state & 1) D.add_arc(u, v);
            if (next_state & 2) D.add_arc(v, u);

            bool ok = D.is_indom_free();
            if (ok && require_sf) ok = D.is_source_free();
            if (ok && cls == CLS_ALPHA2 && next_state == 0) ok = D.is_alpha_le_2();

            if (!ok) {
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (cur_state & 1) D.add_arc(u, v);
                if (cur_state & 2) D.add_arc(v, u);
                continue;
            }

            EvalResult nxt = evaluate_digraph(D, target_v0 ? 0 : -1);
            double nxt_obj = eval_obj(nxt);
            total_evals++;
            record(D, nxt);

            if (nxt_obj <= cur_obj || U(rng) < std::exp((cur_obj - nxt_obj) / temp)) {
                cur = nxt;
                cur_obj = nxt_obj;
            } else {
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (cur_state & 1) D.add_arc(u, v);
                if (cur_state & 2) D.add_arc(v, u);
            }
            if (best_t1cov < 1.0 - 1e-7 && fail_t1cov >= 3) break;
        }
        if (best_t1cov < 1.0 - 1e-7 && fail_t1cov >= 3) break;
    }

    printf("%-28s n=%2d evals=%6d min_t1cov=%.4f (fails=%d) min_txp=%.4f (fails=%d) min_|Q1cov|=%2d min_|Qxp|=%2d max_|B|=%d\n",
           name, n, total_evals, best_t1cov, fail_t1cov, best_txplus, fail_txplus, min_q1cov, min_qxplus, max_b);
    fflush(stdout);
    if (best_t1cov < 1.0 - 1e-7 && has_best_D) {
        print_digraph(best_D, "COUNTEREXAMPLE t_1cov < 1");
    } else if (best_txplus < 1.0 - 1e-7 && has_best_xp) {
        printf("  [note: {x} U Q' failed with min_txp=%.4f while full Q_1cov succeeded!]\n", best_txplus);
    }
}

int main() {
    printf("=== Wave 1: Targeted SA for In-Domination-Free Self-Sufficiency t(x) >= 1 ===\n");
    run_sa("cobip_ori_sf_v0",     8,  CLS_COBIP, false, true,  30, 800, true, 101);
    run_sa("cobip_ori_sf_v0",     10, CLS_COBIP, false, true,  30, 800, true, 102);
    run_sa("cobip_dig_gen_v0",    10, CLS_COBIP, true,  false, 30, 800, true, 103);
    run_sa("cobip_ori_sf_v0",     12, CLS_COBIP, false, true,  20, 600, true, 104);

    run_sa("alpha2_ori_sf_v0",    9,  CLS_ALPHA2, false, true,  30, 800, true, 201);
    run_sa("alpha2_ori_sf_v0",    11, CLS_ALPHA2, false, true,  25, 700, true, 202);
    run_sa("alpha2_dig_gen_v0",   10, CLS_ALPHA2, true,  false, 25, 700, true, 203);

    run_sa("4col_ori_sf_v0",      8,  CLS_4COL, false, true,  30, 800, true, 301);
    run_sa("4col_ori_sf_v0",      10, CLS_4COL, false, true,  25, 700, true, 302);
    run_sa("4col_dig_gen_v0",     10, CLS_4COL, true,  false, 25, 700, true, 303);
    run_sa("4col_ori_sf_v0",      12, CLS_4COL, false, true,  15, 500, true, 304);

    run_sa("gen_ori_sf_all",      7,  CLS_GENERAL, false, true,  40, 800, false, 401);
    run_sa("gen_ori_sf_v0",       8,  CLS_GENERAL, false, true,  40, 900, true,  402);
    run_sa("gen_ori_gen_v0",      8,  CLS_GENERAL, false, false, 40, 900, true,  403);
    run_sa("gen_dig_gen_v0",      9,  CLS_GENERAL, true,  false, 35, 800, true,  404);
    run_sa("gen_ori_sf_v0",       10, CLS_GENERAL, false, true,  30, 800, true,  405);
    run_sa("gen_ori_sf_v0",       11, CLS_GENERAL, false, true,  20, 600, true,  406);
    return 0;
}
