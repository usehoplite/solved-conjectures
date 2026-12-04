#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

using u32 = uint32_t;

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
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    inline u32 all_mask() const { return (n == 32) ? ~0u : ((1u << n) - 1u); }

    bool is_indom_free() const {
        for (int u = 0; u < n; ++u) {
            u32 ou = out[u], iu = in[u];
            while (ou) {
                int v = __builtin_ctz(ou);
                ou &= ou - 1;
                if ((iu & ~in[v]) == 0) return false;
            }
        }
        return true;
    }
    bool is_weak_indom_free() const {
        for (int u = 0; u < n; ++u)
            for (int v = 0; v < n; ++v)
                if (u != v && (in[u] & ~in[v]) == 0) return false;
        return true;
    }
    bool is_outdom_free() const {
        for (int u = 0; u < n; ++u) {
            u32 pu = out[u] | (1u << u);
            for (int v = 0; v < n; ++v) {
                if (u == v) continue;
                u32 pv = out[v] | (1u << v);
                if ((pv & ~pu) == 0) return false;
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
            u32 na = (~sym[a]) & all_mask() & ~((1u << (a + 1)) - 1u);
            while (na) {
                int b = __builtin_ctz(na);
                na &= na - 1;
                u32 nab = (~(sym[a] | sym[b])) & all_mask() & ~((1u << (b + 1)) - 1u);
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
    u32 blockers(int x) const {
        u32 p1 = out[x] | (1u << x);
        u32 p2 = n_plus_closed(p1);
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
        if (dom2 == full) qks.push_back(cur);
        if (avail == 0) return;
        while (avail) {
            int v = __builtin_ctz(avail);
            avail &= avail - 1;
            u32 navail = avail & ~sym[v];
            u32 ndom2 = dom2 | (1u << v) | D.out[v];
            u32 ov = D.out[v];
            while (ov) {
                int w = __builtin_ctz(ov);
                ov &= ov - 1;
                ndom2 |= D.out[w];
            }
            self(self, cur | (1u << v), navail, ndom2);
        }
    };
    dfs(dfs, 0u, full, 0u);
}

double solve_game_val(const std::vector<u32>& cov_masks, u32 target_mask) {
    if (target_mask == 0) return 1.0;
    if (cov_masks.empty()) return 0.0;
    std::vector<int> rows;
    u32 tm = target_mask;
    while (tm) { rows.push_back(__builtin_ctz(tm)); tm &= tm - 1; }
    int m = (int)rows.size();
    std::vector<u32> cols;
    for (u32 cm : cov_masks) {
        u32 c = cm & target_mask;
        if (c == target_mask) return 1.0;
        if (c != 0) cols.push_back(c);
    }
    if (cols.empty()) return 0.0;
    std::sort(cols.begin(), cols.end());
    cols.erase(std::unique(cols.begin(), cols.end()), cols.end());
    std::vector<u32> nd_cols;
    for (size_t i = 0; i < cols.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < cols.size(); ++j)
            if (i != j && (cols[i] & ~cols[j]) == 0) { dom = true; break; }
        if (!dom) nd_cols.push_back(cols[i]);
    }
    u32 uni = 0;
    for (u32 c : nd_cols) uni |= c;
    if (uni != target_mask) return 0.0;
    int R = (int)nd_cols.size(), C = m;
    std::vector<double> T((R + 1) * (C + 1), 0.0);
    auto at = [&](int r, int c) -> double& { return T[r * (C + 1) + c]; };
    for (int j = 0; j < R; ++j) {
        for (int i = 0; i < m; ++i)
            if ((nd_cols[j] >> rows[i]) & 1u) at(j, i) = 1.0;
        at(j, C) = 1.0;
    }
    for (int i = 0; i < m; ++i) at(R, i) = -1.0;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int enter = -1;
        for (int c = 0; c < C; ++c) if (at(R, c) < -EPS) { enter = c; break; }
        if (enter == -1) break;
        int leave = -1; double best = 1e300;
        for (int r = 0; r < R; ++r) {
            double a = at(r, enter);
            if (a > EPS) {
                double ratio = at(r, C) / a;
                if (ratio < best - 1e-13) { best = ratio; leave = r; }
            }
        }
        if (leave == -1) return 0.0;
        double inv = 1.0 / at(leave, enter);
        for (int c = 0; c <= C; ++c) if (c != enter) at(leave, c) *= inv;
        at(leave, enter) = inv;
        for (int r = 0; r <= R; ++r) {
            if (r == leave) continue;
            double f = at(r, enter);
            if (std::abs(f) < 1e-15) continue;
            for (int c = 0; c <= C; ++c) if (c != enter) at(r, c) -= f * at(leave, c);
            at(r, enter) = -f * inv;
        }
    }
    double opt = at(R, C);
    return (opt <= EPS) ? 1.0 : (1.0 / opt);
}

void print_digraph(const Digraph& D, const char* label) {
    printf("  [%s] n=%d indom=%d weak=%d outdom=%d sf=%d a2=%d |B(0)|=%d arcs=[",
           label, D.n, D.is_indom_free(), D.is_weak_indom_free(), D.is_outdom_free(),
           D.is_source_free(), D.is_alpha_le_2(), __builtin_popcount(D.blockers(0)));
    bool first = true;
    for (int u = 0; u < D.n; ++u)
        for (int v = 0; v < D.n; ++v)
            if (D.has_arc(u, v)) { if (!first) printf(", "); printf("(%d,%d)", u, v); first = false; }
    printf("]\n");
}

enum GraphClass { CLS_COBIP, CLS_ALPHA2, CLS_3COL, CLS_4COL, CLS_GENERAL };
enum AttackMode { MODE_EMPTY_Q1COV, MODE_SMALL_T, MODE_B1_T };

Digraph init_graph(int n, GraphClass cls, bool digons, bool sf, bool weak_if, bool outdom_f, std::mt19937& rng) {
    Digraph D;
    std::uniform_real_distribution<double> U(0.0, 1.0);
    int s1 = n / 2;
    for (int att = 0; att < 5000; ++att) {
        D.clear(n);
        if (cls == CLS_COBIP) {
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    bool same = (i < s1 && j < s1) || (i >= s1 && j >= s1);
                    double r = U(rng);
                    if (same) {
                        if (digons && r < 0.12) { D.add_arc(i, j); D.add_arc(j, i); }
                        else if (r < 0.56) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    } else {
                        if (r < 0.30) D.add_arc(i, j);
                        else if (r < 0.60) D.add_arc(j, i);
                        else if (digons && r < 0.66) { D.add_arc(i, j); D.add_arc(j, i); }
                    }
                }
        } else if (cls == CLS_ALPHA2) {
            u32 ne[32] = {};
            std::vector<std::pair<int,int>> ps;
            for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) ps.push_back({i, j});
            std::shuffle(ps.begin(), ps.end(), rng);
            for (auto [i, j] : ps) {
                if ((ne[i] & ne[j]) == 0 && U(rng) < 0.35) {
                    ne[i] |= (1u << j); ne[j] |= (1u << i);
                } else {
                    double r = U(rng);
                    if (digons && r < 0.10) { D.add_arc(i, j); D.add_arc(j, i); }
                    else if (r < 0.55) D.add_arc(i, j);
                    else D.add_arc(j, i);
                }
            }
        } else if (cls == CLS_3COL || cls == CLS_4COL) {
            int k = (cls == CLS_3COL) ? 3 : 4;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    if ((i % k) == (j % k)) continue;
                    double r = U(rng);
                    if (r < 0.35) D.add_arc(i, j);
                    else if (r < 0.70) D.add_arc(j, i);
                    else if (digons && r < 0.78) { D.add_arc(i, j); D.add_arc(j, i); }
                }
        } else {
            double p = 0.28 + 0.12 * U(rng);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    double r = U(rng);
                    if (r < p) D.add_arc(i, j);
                    else if (r < 2 * p) D.add_arc(j, i);
                    else if (digons && r < 2 * p + 0.08) { D.add_arc(i, j); D.add_arc(j, i); }
                }
        }
        if (!D.is_indom_free()) continue;
        if (sf && !D.is_source_free()) continue;
        if (weak_if && !D.is_weak_indom_free()) continue;
        if (outdom_f && !D.is_outdom_free()) continue;
        return D;
    }
    return D;
}

void run_attack(const char* name, int n, GraphClass cls, AttackMode mode,
                bool digons, bool sf, bool weak_if, bool outdom_f,
                int restarts, int steps, uint64_t seed) {
    std::mt19937 rng(seed);
    std::uniform_real_distribution<double> U(0.0, 1.0);
    int s1 = n / 2;
    int kcol = (cls == CLS_3COL) ? 3 : (cls == CLS_4COL ? 4 : 0);

    int min_q1cov = 1000000;
    double min_t = 2.0;
    int evals = 0, hits = 0;
    Digraph best_D;
    bool has_best = false;

    auto score = [&](const Digraph& D, int& q1cov_cnt, double& tval) -> double {
        std::vector<u32> qks;
        enumerate_qks(D, qks);
        u32 np0 = D.out[0] | 1u;
        u32 m0 = D.non_neighbors(0);
        int b0 = __builtin_popcount(D.blockers(0));
        std::vector<u32> cov;
        for (u32 q : qks) {
            u32 npq = D.n_plus_closed(q);
            if ((np0 & ~npq) == 0) cov.push_back(npq);
        }
        q1cov_cnt = (int)cov.size();
        if (mode == MODE_EMPTY_Q1COV) {
            tval = (q1cov_cnt == 0) ? 0.0 : 1.0;
            return (double)q1cov_cnt - 0.05 * std::min(b0, 6);
        }
        tval = 2.0 * solve_game_val(cov, m0);
        if (tval > 2.0) tval = 2.0;
        if (mode == MODE_B1_T) {
            if (b0 != 1) return 3.0 + std::abs(b0 - 1) * 0.5 + 0.1 * tval;
            return tval + 0.002 * std::min(q1cov_cnt, 20);
        }
        return tval + 0.002 * std::min(q1cov_cnt, 20) - 0.005 * std::min(b0, 5);
    };

    for (int rep = 0; rep < restarts; ++rep) {
        Digraph D = init_graph(n, cls, digons, sf, weak_if, outdom_f, rng);
        if (!D.is_indom_free() || (sf && !D.is_source_free()) ||
            (weak_if && !D.is_weak_indom_free()) || (outdom_f && !D.is_outdom_free())) continue;

        int qc; double tv;
        double cur_obj = score(D, qc, tv);
        evals++;
        auto check_rec = [&](const Digraph& G, int q, double t) {
            if (q < min_q1cov) min_q1cov = q;
            bool is_hit = false;
            if (mode == MODE_EMPTY_Q1COV) {
                if (q == 0) { is_hit = true; best_D = G; has_best = true; min_t = 0.0; }
            } else if (mode == MODE_B1_T) {
                if (__builtin_popcount(G.blockers(0)) == 1 && t < min_t - 1e-9) {
                    min_t = t; best_D = G; has_best = true;
                }
                if (__builtin_popcount(G.blockers(0)) == 1 && t < 1.0 - 1e-7) is_hit = true;
            } else {
                if (t < min_t - 1e-9) { min_t = t; best_D = G; has_best = true; }
                if (t < 1.0 - 1e-7) is_hit = true;
            }
            if (is_hit) hits++;
        };
        check_rec(D, qc, tv);

        for (int st = 0; st < steps; ++st) {
            double temp = (mode == MODE_EMPTY_Q1COV ? 1.5 : 0.08) * std::pow(0.01, (double)st / steps);
            int u = rng() % n, v = rng() % (n - 1);
            if (v >= u) v++;
            if (u > v) std::swap(u, v);
            if (kcol > 0 && (u % kcol) == (v % kcol)) continue;
            int cur_s = (D.has_arc(u, v) ? 1 : 0) | (D.has_arc(v, u) ? 2 : 0);
            bool must_adj = (cls == CLS_COBIP && ((u < s1 && v < s1) || (u >= s1 && v >= s1)));
            int allowed[4], na = 0;
            if (!must_adj) allowed[na++] = 0;
            allowed[na++] = 1; allowed[na++] = 2;
            if (digons) allowed[na++] = 3;
            int nxt_s = allowed[rng() % na];
            if (nxt_s == cur_s) continue;

            D.rem_arc(u, v); D.rem_arc(v, u);
            if (nxt_s & 1) D.add_arc(u, v);
            if (nxt_s & 2) D.add_arc(v, u);

            bool ok = D.is_indom_free();
            if (ok && sf) ok = D.is_source_free();
            if (ok && weak_if) ok = D.is_weak_indom_free();
            if (ok && outdom_f) ok = D.is_outdom_free();
            if (ok && cls == CLS_ALPHA2 && nxt_s == 0) ok = D.is_alpha_le_2();

            if (!ok) {
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (cur_s & 1) D.add_arc(u, v);
                if (cur_s & 2) D.add_arc(v, u);
                continue;
            }
            int nqc; double ntv;
            double nxt_obj = score(D, nqc, ntv);
            evals++;
            check_rec(D, nqc, ntv);
            if (nxt_obj <= cur_obj || U(rng) < std::exp((cur_obj - nxt_obj) / temp)) {
                cur_obj = nxt_obj;
            } else {
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (cur_s & 1) D.add_arc(u, v);
                if (cur_s & 2) D.add_arc(v, u);
            }
            if (hits >= 1) break;
        }
        if (hits >= 1) break;
    }
    printf("%-30s n=%2d evals=%6d min_|Q1cov|=%2d min_t=%.4f hits=%d\n",
           name, n, evals, min_q1cov, min_t, hits);
    fflush(stdout);
    if (hits > 0 && has_best) print_digraph(best_D, name);
}

int main() {
    printf("=== Part A: Direct Attack on Q_1cov(0) = empty (in-domination-free) ===\n");
    run_attack("empty_gen_ori_sf",    8,  CLS_GENERAL, MODE_EMPTY_Q1COV, false, true,  false, false, 40, 1000, 1001);
    run_attack("empty_gen_ori_sf",    9,  CLS_GENERAL, MODE_EMPTY_Q1COV, false, true,  false, false, 40, 1000, 1002);
    run_attack("empty_gen_ori_sf",    10, CLS_GENERAL, MODE_EMPTY_Q1COV, false, true,  false, false, 35, 900,  1003);
    run_attack("empty_gen_dig_gen",   10, CLS_GENERAL, MODE_EMPTY_Q1COV, true,  false, false, false, 35, 900,  1004);
    run_attack("empty_cobip_ori_sf",  10, CLS_COBIP,   MODE_EMPTY_Q1COV, false, true,  false, false, 35, 900,  1005);
    run_attack("empty_cobip_ori_sf",  12, CLS_COBIP,   MODE_EMPTY_Q1COV, false, true,  false, false, 25, 700,  1006);
    run_attack("empty_alpha2_ori_sf", 10, CLS_ALPHA2,  MODE_EMPTY_Q1COV, false, true,  false, false, 35, 900,  1007);
    run_attack("empty_4col_ori_sf",   10, CLS_4COL,    MODE_EMPTY_Q1COV, false, true,  false, false, 35, 900,  1008);

    printf("\n=== Part B: Smallest n for t(0) < 1 & Stronger Domination-Free ===\n");
    run_attack("small_gen_ori_sf",    6,  CLS_GENERAL, MODE_SMALL_T, false, true,  false, false, 50, 800, 2001);
    run_attack("small_gen_ori_sf",    7,  CLS_GENERAL, MODE_SMALL_T, false, true,  false, false, 60, 1000, 2002);
    run_attack("small_3col_ori_sf",   8,  CLS_3COL,    MODE_SMALL_T, false, true,  false, false, 40, 900, 2003);
    run_attack("small_3col_ori_sf",   9,  CLS_3COL,    MODE_SMALL_T, false, true,  false, false, 40, 900, 2004);
    run_attack("small_alpha2_ori_sf", 8,  CLS_ALPHA2,  MODE_SMALL_T, false, true,  false, false, 50, 1000, 2005);
    run_attack("small_cobip_ori_sf",  8,  CLS_COBIP,   MODE_SMALL_T, false, true,  false, false, 40, 900, 2006);
    run_attack("small_cobip_ori_sf",  9,  CLS_COBIP,   MODE_SMALL_T, false, true,  false, false, 40, 900, 2007);
    run_attack("small_cobip_ori_sf",  10, CLS_COBIP,   MODE_SMALL_T, false, true,  false, false, 50, 1000, 2008);
    run_attack("small_cobip_ori_sf",  11, CLS_COBIP,   MODE_SMALL_T, false, true,  false, false, 40, 900, 2009);
    run_attack("both_domf_gen_sf",    10, CLS_GENERAL, MODE_SMALL_T, false, true,  true,  true,  40, 1000, 2010);
    run_attack("both_domf_cobip_sf",  12, CLS_COBIP,   MODE_SMALL_T, false, true,  true,  true,  30, 800, 2011);

    printf("\n=== Part C: |B(0)| = 1 Attack on t(0) < 1 ===\n");
    run_attack("b1_gen_ori_sf",       9,  CLS_GENERAL, MODE_B1_T, false, true, false, false, 40, 1000, 3001);
    run_attack("b1_4col_ori_sf",      10, CLS_4COL,    MODE_B1_T, false, true, false, false, 40, 1000, 3002);
    run_attack("b1_alpha2_ori_sf",    10, CLS_ALPHA2,  MODE_B1_T, false, true, false, false, 40, 1000, 3003);
    run_attack("b1_cobip_ori_sf",     10, CLS_COBIP,   MODE_B1_T, false, true, false, false, 40, 1000, 3004);
    return 0;
}
