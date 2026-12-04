#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct LPResult {
    bool feasible = false;
    double val = 0.0;
    vector<double> x;
};

static LPResult solve_lp_min(const vector<double>& c,
                             const vector<vector<double>>& A_ge,
                             const vector<double>& b_ge,
                             const vector<vector<double>>& A_eq,
                             const vector<double>& b_eq) {
    int n_vars = (int)c.size();
    int n_ge = (int)A_ge.size();
    int n_eq = (int)A_eq.size();
    int m = n_ge + n_eq;
    int total_orig = n_vars + n_ge;
    int n_tot = total_orig + m;

    vector<vector<double>> tab(m, vector<double>(n_tot + 1, 0.0));
    for (int i = 0; i < n_ge; ++i) {
        double sgn = (b_ge[i] < 0) ? -1.0 : 1.0;
        for (int j = 0; j < n_vars; ++j) tab[i][j] = sgn * A_ge[i][j];
        tab[i][n_vars + i] = -sgn;
        tab[i][total_orig + i] = 1.0;
        tab[i][n_tot] = sgn * b_ge[i];
    }
    for (int i = 0; i < n_eq; ++i) {
        int r = n_ge + i;
        double sgn = (b_eq[i] < 0) ? -1.0 : 1.0;
        for (int j = 0; j < n_vars; ++j) tab[r][j] = sgn * A_eq[i][j];
        tab[r][total_orig + r] = 1.0;
        tab[r][n_tot] = sgn * b_eq[i];
    }

    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = total_orig + i;

    vector<double> obj(n_tot + 1, 0.0);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j <= n_tot; ++j) obj[j] -= tab[i][j];
    }
    for (int i = 0; i < m; ++i) obj[total_orig + i] = 0.0;

    auto pivot = [&](vector<vector<double>>& T, vector<double>& O, vector<int>& B, int pr, int pc) {
        int cols = (int)O.size();
        double pv = T[pr][pc];
        double inv = 1.0 / pv;
        auto& rp = T[pr];
        for (int j = 0; j < cols; ++j) rp[j] *= inv;
        for (int i = 0; i < (int)T.size(); ++i) {
            if (i == pr) continue;
            double f = T[i][pc];
            if (fabs(f) > 1e-13) {
                auto& ri = T[i];
                for (int j = 0; j < cols; ++j) ri[j] -= f * rp[j];
            }
        }
        double f = O[pc];
        if (fabs(f) > 1e-13) {
            for (int j = 0; j < cols; ++j) O[j] -= f * rp[j];
        }
        B[pr] = pc;
    };

    auto run_simplex = [&](vector<vector<double>>& T, vector<double>& O, vector<int>& B, int active_cols) -> bool {
        int m_r = (int)T.size();
        int rhs_col = (int)O.size() - 1;
        for (int iter = 0; iter < 5000; ++iter) {
            int pc = -1;
            double best_rc = -1e-9;
            for (int j = 0; j < active_cols; ++j) {
                if (O[j] < best_rc) {
                    best_rc = O[j];
                    pc = j;
                }
            }
            if (pc == -1) return true;
            int pr = -1;
            double best_ratio = numeric_limits<double>::infinity();
            for (int i = 0; i < m_r; ++i) {
                double a = T[i][pc];
                if (a > 1e-11) {
                    double ratio = T[i][rhs_col] / a;
                    if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && B[i] < B[pr])) {
                        best_ratio = ratio;
                        pr = i;
                    }
                }
            }
            if (pr == -1) return false;
            pivot(T, O, B, pr, pc);
        }
        return false;
    };

    if (!run_simplex(tab, obj, basis, n_tot)) return {false, 0.0, {}};
    if (-obj[n_tot] > 1e-7) return {false, 0.0, {}};

    for (int i = 0; i < m; ++i) {
        if (basis[i] >= total_orig) {
            int pc = -1;
            for (int j = 0; j < total_orig; ++j) {
                if (fabs(tab[i][j]) > 1e-10) { pc = j; break; }
            }
            if (pc != -1) pivot(tab, obj, basis, i, pc);
        }
    }

    vector<vector<double>> tab2;
    vector<int> basis2;
    for (int i = 0; i < m; ++i) {
        if (basis[i] >= total_orig) continue;
        vector<double> r(total_orig + 1);
        for (int j = 0; j < total_orig; ++j) r[j] = tab[i][j];
        r[total_orig] = tab[i][n_tot];
        tab2.push_back(move(r));
        basis2.push_back(basis[i]);
    }
    int m2 = (int)tab2.size();
    vector<double> c_full(total_orig, 0.0);
    for (int j = 0; j < n_vars; ++j) c_full[j] = c[j];
    vector<double> obj2(total_orig + 1, 0.0);
    for (int j = 0; j < total_orig; ++j) obj2[j] = c_full[j];
    for (int i = 0; i < m2; ++i) {
        double cb = c_full[basis2[i]];
        if (fabs(cb) > 1e-13) {
            for (int j = 0; j <= total_orig; ++j) obj2[j] -= cb * tab2[i][j];
        }
    }
    if (!run_simplex(tab2, obj2, basis2, total_orig)) return {false, 0.0, {}};
    LPResult res;
    res.feasible = true;
    res.val = -obj2[total_orig];
    res.x.assign(n_vars, 0.0);
    for (int i = 0; i < m2; ++i) {
        if (basis2[i] < n_vars) res.x[basis2[i]] = tab2[i][total_orig];
    }
    return res;
}

static void enumerate_qks(int n, const vector<int>& adj, vector<int>& qks) {
    qks.clear();
    if (n == 0) { qks.push_back(0); return; }
    int full = (1 << n) - 1;
    int out1[16], out2[16], undir[16];
    for (int v = 0; v < n; ++v) out1[v] = adj[v] | (1 << v);
    for (int v = 0; v < n; ++v) {
        int m = out1[v], a = adj[v];
        while (a) {
            int u = __builtin_ctz(a);
            m |= out1[u];
            a &= a - 1;
        }
        out2[v] = m;
        undir[v] = 0;
    }
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (((adj[u] >> v) & 1) || ((adj[v] >> u) & 1)) undir[u] |= (1 << v);

    auto dfs = [&](auto& self, int v, int cur, int forb, int dom2) -> void {
        if (dom2 == full) { qks.push_back(cur); return; }
        if (v == n) return;
        int rem = (~forb) & (full ^ ((1 << v) - 1));
        int rc = dom2;
        while (rem) {
            int u = __builtin_ctz(rem);
            rc |= out2[u];
            rem &= rem - 1;
        }
        if (rc != full) return;
        if (!((forb >> v) & 1))
            self(self, v + 1, cur | (1 << v), forb | undir[v] | (1 << v), dom2 | out2[v]);
        self(self, v + 1, cur, forb, dom2);
    };
    dfs(dfs, 0, 0, 0, 0);
}

static bool is_source_free(int n, const vector<int>& adj) {
    for (int v = 0; v < n; ++v) {
        bool has_in = false;
        for (int u = 0; u < n; ++u) if ((adj[u] >> v) & 1) { has_in = true; break; }
        if (!has_in) return false;
    }
    return true;
}

static bool is_indom_free(int n, const vector<int>& adj) {
    int in_m[16] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1) in_m[v] |= (1 << u);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (u != v && ((adj[u] >> v) & 1) && ((in_m[u] & ~in_m[v]) == 0))
                return false;
    return true;
}

static int independence_number(int n, const vector<int>& adj) {
    int undir[16] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (((adj[u] >> v) & 1) || ((adj[v] >> u) & 1)) undir[u] |= (1 << v);
    int best = 0;
    auto dfs = [&](auto& self, int sz, int avail) -> void {
        if (sz + __builtin_popcount(avail) <= best) return;
        if (!avail) { best = max(best, sz); return; }
        int u = __builtin_ctz(avail);
        int lb = 1 << u;
        self(self, sz + 1, avail & ~undir[u] & ~lb);
        self(self, sz, avail & ~lb);
    };
    dfs(dfs, 0, (1 << n) - 1);
    return best;
}

static int closed_out(const vector<int>& adj, int qm) {
    int m = qm, t = qm;
    while (t) {
        int u = __builtin_ctz(t);
        m |= adj[u];
        t &= t - 1;
    }
    return m;
}

struct CLEval {
    bool ok = true;
    double min_p_star = 1.0;
    double cl_avg_emin = 1.0, cl_max_emin = 1.0;
    double cl_avg_emax = 1.0, cl_max_emax = 1.0;
    double cl_avg_dmin = 1.0, cl_max_dmin = 1.0;
    double cl_avg_dmax = 1.0, cl_max_dmax = 1.0;
};

static CLEval eval_cl(int n, const vector<int>& adj, const vector<double>& w, bool compute_lp) {
    CLEval res;
    int full = (1 << n) - 1;
    int in_m[16] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1) in_m[v] |= (1 << u);

    res.min_p_star = 1e9;
    res.cl_avg_emin = res.cl_avg_emax = res.cl_avg_dmin = res.cl_avg_dmax = 0.0;
    res.cl_max_emin = res.cl_max_emax = res.cl_max_dmin = res.cl_max_dmax = -1e9;

    vector<int> sub_qks;
    for (int x = 0; x < n; ++x) {
        int hx_mask = full & ~(adj[x] | (1 << x));
        vector<int> verts;
        int pos[16];
        for (int v = 0; v < n; ++v) {
            if ((hx_mask >> v) & 1) { pos[v] = (int)verts.size(); verts.push_back(v); }
            else pos[v] = -1;
        }
        int k = (int)verts.size();
        if (k == 0) {
            res.min_p_star = 0.0;
            int cov = adj[x] | (1 << x);
            double val = 0.0;
            for (int v = 0; v < n; ++v) if ((cov >> v) & 1) val += w[v];
            res.cl_avg_emin += w[x] * val;
            res.cl_avg_emax += w[x] * val;
            res.cl_avg_dmin += w[x] * val;
            res.cl_avg_dmax += w[x] * val;
            res.cl_max_emin = max(res.cl_max_emin, val);
            res.cl_max_emax = max(res.cl_max_emax, val);
            res.cl_max_dmin = max(res.cl_max_dmin, val);
            res.cl_max_dmax = max(res.cl_max_dmax, val);
            continue;
        }
        vector<int> sub_adj(k, 0);
        for (int i = 0; i < k; ++i) {
            int m = adj[verts[i]] & hx_mask;
            int sm = 0;
            while (m) {
                int v = __builtin_ctz(m);
                sm |= (1 << pos[v]);
                m &= m - 1;
            }
            sub_adj[i] = sm;
        }
        enumerate_qks(k, sub_adj, sub_qks);
        int mq = (int)sub_qks.size();
        if (mq == 0 || mq > 180) { res.ok = false; return res; }

        vector<double> lift_vals(mq), hits_in(mq);
        vector<int> sub_cov(mq);
        double w_hx = 0.0;
        for (int i = 0; i < k; ++i) w_hx += w[verts[i]];

        double dmin = 1e9, dmax = -1e9;
        for (int q = 0; q < mq; ++q) {
            int sq = sub_qks[q];
            int oq = 0;
            for (int i = 0; i < k; ++i) if ((sq >> i) & 1) oq |= (1 << verts[i]);
            bool hit = (oq & in_m[x]) != 0;
            hits_in[q] = hit ? 1.0 : 0.0;
            int lifted = hit ? oq : (oq | (1 << x));
            int lcov = closed_out(adj, lifted);
            double lv = 0.0;
            for (int v = 0; v < n; ++v) if ((lcov >> v) & 1) lv += w[v];
            lift_vals[q] = lv;
            int sc = closed_out(sub_adj, sq);
            sub_cov[q] = sc;
            double sw = 0.0;
            for (int i = 0; i < k; ++i) if ((sc >> i) & 1) sw += w[verts[i]];
            if (2.0 * sw >= w_hx - 1e-12) {
                dmin = min(dmin, lv);
                dmax = max(dmax, lv);
            }
        }
        if (dmin > 1e8) { res.ok = false; return res; }
        res.cl_avg_dmin += w[x] * dmin;
        res.cl_avg_dmax += w[x] * dmax;
        res.cl_max_dmin = max(res.cl_max_dmin, dmin);
        res.cl_max_dmax = max(res.cl_max_dmax, dmax);

        if (compute_lp) {
            vector<vector<double>> A_ge(k, vector<double>(mq, 0.0));
            vector<double> b_ge(k, 0.5);
            for (int i = 0; i < k; ++i)
                for (int q = 0; q < mq; ++q)
                    if ((sub_cov[q] >> i) & 1) A_ge[i][q] = 1.0;
            vector<vector<double>> A_eq(1, vector<double>(mq, 1.0));
            vector<double> b_eq(1, 1.0);

            auto lp_p = solve_lp_min(hits_in, A_ge, b_ge, A_eq, b_eq);
            if (!lp_p.feasible) { res.ok = false; return res; }
            res.min_p_star = min(res.min_p_star, lp_p.val);

            auto lp_emin = solve_lp_min(lift_vals, A_ge, b_ge, A_eq, b_eq);
            vector<double> neg_lv(mq);
            for (int q = 0; q < mq; ++q) neg_lv[q] = -lift_vals[q];
            auto lp_emax = solve_lp_min(neg_lv, A_ge, b_ge, A_eq, b_eq);
            if (!lp_emin.feasible || !lp_emax.feasible) { res.ok = false; return res; }

            double emin = lp_emin.val, emax = -lp_emax.val;
            res.cl_avg_emin += w[x] * emin;
            res.cl_avg_emax += w[x] * emax;
            res.cl_max_emin = max(res.cl_max_emin, emin);
            res.cl_max_emax = max(res.cl_max_emax, emax);
        }
    }
    return res;
}

static void print_adj(const string& tag, int n, const vector<int>& adj, const vector<double>& w, double score) {
    cout << tag << " n=" << n << " alpha=" << independence_number(n, adj)
         << " sf=" << is_source_free(n, adj) << " indom=" << is_indom_free(n, adj)
         << " score=" << fixed << setprecision(6) << score << " adj=[";
    for (int i = 0; i < n; ++i) cout << (i ? "," : "") << adj[i];
    cout << "] w=[";
    for (int i = 0; i < n; ++i) cout << (i ? "," : "") << setprecision(4) << w[i];
    cout << "]" << endl;
}

int main() {
    mt19937_64 rng(42);

    cout << "=== PHASE 1: p_x^* <= 1/2 on non-tournaments (alpha >= 2, sf+indom-free) ===" << endl;
    {
        double max_min_p_alpha2 = -1.0;
        vector<int> best_adj_a2;
        int best_n_a2 = 0;
        double max_min_p_alpha3 = -1.0;
        vector<int> best_adj_a3;
        int best_n_a3 = 0;
        int fail_a2 = 0, fail_a3 = 0, tested_a2 = 0, tested_a3 = 0;

        for (int n = 4; n <= 9; ++n) {
            int trials = (n <= 7) ? 800 : 400;
            for (int t = 0; t < trials; ++t) {
                vector<int> adj(n, 0);
                double p_edge = (t % 3 == 0) ? 0.45 : ((t % 3 == 1) ? 0.65 : 0.8);
                bool allow_digon = (t % 2 == 1);
                uniform_real_distribution<double> U(0.0, 1.0);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (allow_digon) {
                            if (U(rng) < p_edge * 0.5) adj[u] |= (1 << v);
                            if (U(rng) < p_edge * 0.5) adj[v] |= (1 << u);
                        } else {
                            if (U(rng) < p_edge) {
                                if (U(rng) < 0.5) adj[u] |= (1 << v);
                                else adj[v] |= (1 << u);
                            }
                        }
                    }
                }
                if (!is_source_free(n, adj) || !is_indom_free(n, adj)) continue;
                int al = independence_number(n, adj);
                if (al < 2) continue;
                vector<double> w(n, 1.0 / n);
                auto ev = eval_cl(n, adj, w, true);
                if (!ev.ok) continue;
                if (al == 2) {
                    tested_a2++;
                    if (ev.min_p_star > 0.5 + 1e-7) fail_a2++;
                    if (ev.min_p_star > max_min_p_alpha2) {
                        max_min_p_alpha2 = ev.min_p_star;
                        best_adj_a2 = adj; best_n_a2 = n;
                    }
                } else if (al >= 3) {
                    tested_a3++;
                    if (ev.min_p_star > 0.5 + 1e-7) fail_a3++;
                    if (ev.min_p_star > max_min_p_alpha3) {
                        max_min_p_alpha3 = ev.min_p_star;
                        best_adj_a3 = adj; best_n_a3 = n;
                    }
                }
            }
        }
        cout << "alpha=2: tested=" << tested_a2 << " fails(>1/2)=" << fail_a2
             << " max_min_p*=" << fixed << setprecision(6) << max_min_p_alpha2 << endl;
        if (!best_adj_a2.empty()) print_adj("  worst alpha=2 p*:", best_n_a2, best_adj_a2, vector<double>(best_n_a2, 1.0/best_n_a2), max_min_p_alpha2);
        cout << "alpha>=3: tested=" << tested_a3 << " fails(>1/2)=" << fail_a3
             << " max_min_p*=" << fixed << setprecision(6) << max_min_p_alpha3 << endl;
        if (!best_adj_a3.empty()) print_adj("  worst alpha>=3 p*:", best_n_a3, best_adj_a3, vector<double>(best_n_a3, 1.0/best_n_a3), max_min_p_alpha3);
    }

    const char* names[8] = {
        "CL_Avg_Emin", "CL_Max_Emin", "CL_Avg_Emax", "CL_Max_Emax",
        "CL_Avg_Dmin", "CL_Max_Dmin", "CL_Avg_Dmax", "CL_Max_Dmax"
    };

    cout << "\n=== PHASE 2: Joint (H, w) SA Attack on All 8 CL-Lift Objectives (n=5..10) ===" << endl;
    for (int mode = 0; mode < 8; ++mode) {
        bool need_lp = (mode < 4);
        double global_best = 1e9;
        int best_n = 0;
        vector<int> best_adj;
        vector<double> best_w;
        int total_evals = 0;
        int fails = 0;

        for (int n : {5, 6, 7, 8, 9, 10}) {
            int restarts = (n <= 8) ? 12 : 6;
            int steps = (n <= 8) ? 250 : 120;
            for (int r = 0; r < restarts; ++r) {
                bool allow_digon = (r % 2 == 1);
                bool tournament_bias = (r % 4 == 0);
                vector<int> adj(n, 0);
                uniform_real_distribution<double> U(0.0, 1.0);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (tournament_bias) {
                            if (U(rng) < 0.5) adj[u] |= (1 << v);
                            else adj[v] |= (1 << u);
                        } else if (allow_digon) {
                            if (U(rng) < 0.4) adj[u] |= (1 << v);
                            if (U(rng) < 0.4) adj[v] |= (1 << u);
                        } else {
                            if (U(rng) < 0.65) {
                                if (U(rng) < 0.5) adj[u] |= (1 << v);
                                else adj[v] |= (1 << u);
                            }
                        }
                    }
                }
                vector<double> w(n);
                double sw = 0.0;
                for (int i = 0; i < n; ++i) { w[i] = -log(max(1e-9, U(rng))); sw += w[i]; }
                for (int i = 0; i < n; ++i) w[i] /= sw;

                auto score_of = [&](const CLEval& ev) -> double {
                    switch (mode) {
                        case 0: return ev.cl_avg_emin;
                        case 1: return ev.cl_max_emin;
                        case 2: return ev.cl_avg_emax;
                        case 3: return ev.cl_max_emax;
                        case 4: return ev.cl_avg_dmin;
                        case 5: return ev.cl_max_dmin;
                        case 6: return ev.cl_avg_dmax;
                        case 7: return ev.cl_max_dmax;
                    }
                    return 1.0;
                };

                auto cur_ev = eval_cl(n, adj, w, need_lp);
                double cur_sc = cur_ev.ok ? score_of(cur_ev) : 2.0;

                for (int st = 0; st < steps; ++st) {
                    vector<int> nadj = adj;
                    vector<double> nw = w;
                    int mv = rng() % 3;
                    if (mv == 0 || mv == 2) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) {
                            if (allow_digon) {
                                nadj[u] ^= (1 << v);
                            } else {
                                int state = (((nadj[u] >> v) & 1) ? 1 : 0) + (((nadj[v] >> u) & 1) ? 2 : 0);
                                int nstate = (state + 1 + (rng() % 2)) % 3;
                                nadj[u] &= ~(1 << v);
                                nadj[v] &= ~(1 << u);
                                if (nstate == 1) nadj[u] |= (1 << v);
                                else if (nstate == 2) nadj[v] |= (1 << u);
                            }
                        }
                    }
                    if (mv == 1 || mv == 2) {
                        int i = rng() % n;
                        double delta = (U(rng) - 0.5) * 0.25;
                        nw[i] = max(0.0, nw[i] + delta);
                        double s = 0.0;
                        for (double x : nw) s += x;
                        if (s < 1e-9) { nw.assign(n, 1.0 / n); }
                        else for (double& x : nw) x /= s;
                    }
                    auto nev = eval_cl(n, nadj, nw, need_lp);
                    if (!nev.ok) continue;
                    total_evals++;
                    double nsc = score_of(nev);
                    if (nsc < 0.5 - 1e-6) fails++;
                    if (nsc < global_best) {
                        global_best = nsc;
                        best_n = n; best_adj = nadj; best_w = nw;
                    }
                    double temp = 0.04 * pow(0.05, (double)st / steps);
                    if (nsc < cur_sc || U(rng) < exp((cur_sc - nsc) / temp)) {
                        adj = move(nadj);
                        w = move(nw);
                        cur_sc = nsc;
                    }
                }
            }
        }
        cout << names[mode] << ": evals=" << total_evals << " fails(<0.5)=" << fails
             << " min=" << fixed << setprecision(6) << global_best << endl;
        if (!best_adj.empty()) print_adj("  best:", best_n, best_adj, best_w, global_best);
    }

    return 0;
}
