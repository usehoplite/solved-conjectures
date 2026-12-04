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

struct LPResult { bool feasible = false; double val = 0.0; };

static LPResult solve_lp_min(const vector<double>& c,
                             const vector<vector<double>>& A_ge,
                             const vector<double>& b_ge,
                             const vector<vector<double>>& A_eq,
                             const vector<double>& b_eq) {
    int n_vars = (int)c.size(), n_ge = (int)A_ge.size(), n_eq = (int)A_eq.size();
    int m = n_ge + n_eq, total_orig = n_vars + n_ge, n_tot = total_orig + m;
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
    for (int i = 0; i < m; ++i)
        for (int j = 0; j <= n_tot; ++j) obj[j] -= tab[i][j];
    for (int i = 0; i < m; ++i) obj[total_orig + i] = 0.0;

    auto pivot = [&](vector<vector<double>>& T, vector<double>& O, vector<int>& B, int pr, int pc) {
        int cols = (int)O.size();
        double inv = 1.0 / T[pr][pc];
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
        if (fabs(f) > 1e-13)
            for (int j = 0; j < cols; ++j) O[j] -= f * rp[j];
        B[pr] = pc;
    };

    auto run_simplex = [&](vector<vector<double>>& T, vector<double>& O, vector<int>& B, int active_cols) -> bool {
        int m_r = (int)T.size(), rhs_col = (int)O.size() - 1;
        for (int iter = 0; iter < 5000; ++iter) {
            int pc = -1; double best_rc = -1e-9;
            for (int j = 0; j < active_cols; ++j)
                if (O[j] < best_rc) { best_rc = O[j]; pc = j; }
            if (pc == -1) return true;
            int pr = -1; double best_ratio = numeric_limits<double>::infinity();
            for (int i = 0; i < m_r; ++i) {
                double a = T[i][pc];
                if (a > 1e-11) {
                    double ratio = T[i][rhs_col] / a;
                    if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && B[i] < B[pr])) {
                        best_ratio = ratio; pr = i;
                    }
                }
            }
            if (pr == -1) return false;
            pivot(T, O, B, pr, pc);
        }
        return false;
    };

    if (!run_simplex(tab, obj, basis, n_tot)) return {false, 0.0};
    if (-obj[n_tot] > 1e-7) return {false, 0.0};
    for (int i = 0; i < m; ++i) {
        if (basis[i] >= total_orig) {
            int pc = -1;
            for (int j = 0; j < total_orig; ++j)
                if (fabs(tab[i][j]) > 1e-10) { pc = j; break; }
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
        if (fabs(cb) > 1e-13)
            for (int j = 0; j <= total_orig; ++j) obj2[j] -= cb * tab2[i][j];
    }
    if (!run_simplex(tab2, obj2, basis2, total_orig)) return {false, 0.0};
    return {true, -obj2[total_orig]};
}

static void enumerate_qks(int n, const vector<int>& adj, vector<int>& qks) {
    qks.clear();
    if (n == 0) { qks.push_back(0); return; }
    int full = (1 << n) - 1;
    int out1[20], out2[20], undir[20];
    for (int v = 0; v < n; ++v) out1[v] = adj[v] | (1 << v);
    for (int v = 0; v < n; ++v) {
        int m = out1[v], a = adj[v];
        while (a) { int u = __builtin_ctz(a); m |= out1[u]; a &= a - 1; }
        out2[v] = m; undir[v] = 0;
    }
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (((adj[u] >> v) & 1) || ((adj[v] >> u) & 1)) undir[u] |= (1 << v);
    auto dfs = [&](auto& self, int v, int cur, int forb, int dom2) -> void {
        if (v == n) { if (dom2 == full) qks.push_back(cur); return; }
        int rem = (~forb) & (full ^ ((1 << v) - 1));
        int rc = dom2;
        while (rem) { int u = __builtin_ctz(rem); rc |= out2[u]; rem &= rem - 1; }
        if (rc != full) return;
        if (!((forb >> v) & 1))
            self(self, v + 1, cur | (1 << v), forb | undir[v] | (1 << v), dom2 | out2[v]);
        self(self, v + 1, cur, forb, dom2);
    };
    dfs(dfs, 0, 0, 0, 0);
}

static int closed_out(const vector<int>& adj, int qm) {
    int m = qm, t = qm;
    while (t) { int u = __builtin_ctz(t); m |= adj[u]; t &= t - 1; }
    return m;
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
    int in_m[20] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1) in_m[v] |= (1 << u);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (u != v && ((adj[u] >> v) & 1) && ((in_m[u] & ~in_m[v]) == 0)) return false;
    return true;
}

static double eval_metric(int n, const vector<int>& adj, const vector<double>& w, int mode, bool& ok) {
    // mode: 0=CL_Max_Emin, 1=CL_Max_Emax, 2=CL_Max_Dmax, 3=CL_Avg_Emax, 4=CL_Avg_Dmax
    ok = true;
    int full = (1 << n) - 1;
    int in_m[20] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1) in_m[v] |= (1 << u);

    double acc_max = -1e9, acc_avg = 0.0;
    vector<int> sub_qks;
    for (int x = 0; x < n; ++x) {
        int hx_mask = full & ~(adj[x] | (1 << x));
        vector<int> verts;
        int pos[20];
        for (int v = 0; v < n; ++v) {
            if ((hx_mask >> v) & 1) { pos[v] = (int)verts.size(); verts.push_back(v); }
            else pos[v] = -1;
        }
        int k = (int)verts.size();
        if (k == 0) {
            int cov = adj[x] | (1 << x);
            double val = 0.0;
            for (int v = 0; v < n; ++v) if ((cov >> v) & 1) val += w[v];
            acc_max = max(acc_max, val);
            acc_avg += w[x] * val;
            continue;
        }
        vector<int> sub_adj(k, 0);
        for (int i = 0; i < k; ++i) {
            int m = adj[verts[i]] & hx_mask;
            int sm = 0;
            while (m) { int v = __builtin_ctz(m); sm |= (1 << pos[v]); m &= m - 1; }
            sub_adj[i] = sm;
        }
        enumerate_qks(k, sub_adj, sub_qks);
        int mq = (int)sub_qks.size();
        if (mq == 0 || mq > 250) { ok = false; return 2.0; }

        vector<double> lift_vals(mq);
        vector<int> sub_cov(mq);
        double w_hx = 0.0;
        for (int i = 0; i < k; ++i) w_hx += w[verts[i]];

        double dmax = -1e9;
        for (int q = 0; q < mq; ++q) {
            int sq = sub_qks[q];
            int oq = 0;
            for (int i = 0; i < k; ++i) if ((sq >> i) & 1) oq |= (1 << verts[i]);
            bool hit = (oq & in_m[x]) != 0;
            int lifted = hit ? oq : (oq | (1 << x));
            int lcov = closed_out(adj, lifted);
            double lv = 0.0;
            for (int v = 0; v < n; ++v) if ((lcov >> v) & 1) lv += w[v];
            lift_vals[q] = lv;
            int sc = closed_out(sub_adj, sq);
            sub_cov[q] = sc;
            if (mode == 2 || mode == 4) {
                double sw = 0.0;
                for (int i = 0; i < k; ++i) if ((sc >> i) & 1) sw += w[verts[i]];
                if (2.0 * sw >= w_hx - 1e-12) dmax = max(dmax, lv);
            }
        }
        double xval = 0.0;
        if (mode == 2 || mode == 4) {
            if (dmax < -1e8) { ok = false; return 2.0; }
            xval = dmax;
        } else {
            vector<vector<double>> A_ge(k, vector<double>(mq, 0.0));
            vector<double> b_ge(k, 0.5);
            for (int i = 0; i < k; ++i)
                for (int q = 0; q < mq; ++q)
                    if ((sub_cov[q] >> i) & 1) A_ge[i][q] = 1.0;
            vector<vector<double>> A_eq(1, vector<double>(mq, 1.0));
            vector<double> b_eq(1, 1.0);
            if (mode == 0) {
                auto lp = solve_lp_min(lift_vals, A_ge, b_ge, A_eq, b_eq);
                if (!lp.feasible) { ok = false; return 2.0; }
                xval = lp.val;
            } else {
                vector<double> neg_lv(mq);
                for (int q = 0; q < mq; ++q) neg_lv[q] = -lift_vals[q];
                auto lp = solve_lp_min(neg_lv, A_ge, b_ge, A_eq, b_eq);
                if (!lp.feasible) { ok = false; return 2.0; }
                xval = -lp.val;
            }
        }
        acc_max = max(acc_max, xval);
        acc_avg += w[x] * xval;
    }
    return (mode <= 2) ? acc_max : acc_avg;
}

static void print_case(const string& tag, int n, const vector<int>& adj, const vector<double>& w, double score) {
    cout << tag << " n=" << n << " sf=" << is_source_free(n, adj) << " indom=" << is_indom_free(n, adj)
         << " score=" << fixed << setprecision(6) << score << " adj=[";
    for (int i = 0; i < n; ++i) cout << (i ? "," : "") << adj[i];
    cout << "] w=[";
    for (int i = 0; i < n; ++i) cout << (i ? "," : "") << setprecision(4) << w[i];
    cout << "]" << endl;
}

int main() {
    mt19937_64 rng(99991);
    uniform_real_distribution<double> U(0.0, 1.0);

    // 1. Smallest-n tournament attack on CL_Max_Emin (n=7,8,9,10,11,12)
    cout << "=== 1. Smallest-n Tournament Attack on CL_Max_Emin ===" << endl;
    for (int n : {7, 8, 9, 10, 11}) {
        double best = 1e9;
        vector<int> badj; vector<double> bw;
        int fails = 0, evals = 0;
        for (int r = 0; r < 25; ++r) {
            vector<int> adj(n, 0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (U(rng) < 0.5) adj[u] |= (1 << v); else adj[v] |= (1 << u);
            vector<double> w(n);
            double sw = 0;
            for (int i = 0; i < n; ++i) { w[i] = -log(max(1e-9, U(rng))); sw += w[i]; }
            for (double& x : w) x /= sw;
            bool ok;
            double csc = eval_metric(n, adj, w, 0, ok);
            if (!ok) csc = 2.0;
            for (int st = 0; st < 300; ++st) {
                auto nadj = adj; auto nw = w;
                int mv = rng() % 3;
                if (mv != 1) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) {
                        if ((nadj[u] >> v) & 1) { nadj[u] ^= (1 << v); nadj[v] |= (1 << u); }
                        else { nadj[v] ^= (1 << u); nadj[u] |= (1 << v); }
                    }
                }
                if (mv != 0) {
                    int i = rng() % n;
                    nw[i] = max(0.0, nw[i] + (U(rng) - 0.5) * 0.3);
                    double s = accumulate(nw.begin(), nw.end(), 0.0);
                    if (s < 1e-9) nw.assign(n, 1.0 / n); else for (double& x : nw) x /= s;
                }
                double nsc = eval_metric(n, nadj, nw, 0, ok);
                if (!ok) continue;
                evals++;
                if (nsc < 0.5 - 1e-6) fails++;
                if (nsc < best) { best = nsc; badj = nadj; bw = nw; }
                double temp = 0.02 * pow(0.05, (double)st / 300);
                if (nsc < csc || U(rng) < exp((csc - nsc) / temp)) { adj = move(nadj); w = move(nw); csc = nsc; }
            }
        }
        cout << "n=" << n << ": evals=" << evals << " fails=" << fails << " min=" << fixed << setprecision(6) << best << endl;
        if (best < 0.5) print_case("  FAIL:", n, badj, bw, best);
    }

    // 2. Aggressive attack on CL_Max_Dmax and CL_Max_Emax on tournaments n=7..15
    cout << "\n=== 2. Aggressive Tournament Attack on CL_Max_Dmax & CL_Max_Emax (n=7..15) ===" << endl;
    for (int mode : {2, 1}) {
        const char* mname = (mode == 2) ? "CL_Max_Dmax(tourn)" : "CL_Max_Emax(tourn)";
        double best = 1e9; int bn = 0, evals = 0, fails = 0;
        vector<int> badj; vector<double> bw;
        for (int n : {7, 9, 11, 13, 15}) {
            int restarts = (n <= 11) ? 16 : 8;
            int steps = (n <= 11) ? 300 : 120;
            for (int r = 0; r < restarts; ++r) {
                vector<int> adj(n, 0);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (U(rng) < 0.5) adj[u] |= (1 << v); else adj[v] |= (1 << u);
                vector<double> w(n);
                double sw = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log(max(1e-9, U(rng))); sw += w[i]; }
                for (double& x : w) x /= sw;
                bool ok;
                double csc = eval_metric(n, adj, w, mode, ok);
                if (!ok) csc = 2.0;
                for (int st = 0; st < steps; ++st) {
                    auto nadj = adj; auto nw = w;
                    int mv = rng() % 3;
                    if (mv != 1) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) {
                            if ((nadj[u] >> v) & 1) { nadj[u] ^= (1 << v); nadj[v] |= (1 << u); }
                            else { nadj[v] ^= (1 << u); nadj[u] |= (1 << v); }
                        }
                    }
                    if (mv != 0) {
                        int i = rng() % n;
                        nw[i] = max(0.0, nw[i] + (U(rng) - 0.5) * 0.3);
                        double s = accumulate(nw.begin(), nw.end(), 0.0);
                        if (s < 1e-9) nw.assign(n, 1.0 / n); else for (double& x : nw) x /= s;
                    }
                    double nsc = eval_metric(n, nadj, nw, mode, ok);
                    if (!ok) continue;
                    evals++;
                    if (nsc < 0.5 - 1e-6) fails++;
                    if (nsc < best) { best = nsc; bn = n; badj = nadj; bw = nw; }
                    double temp = 0.025 * pow(0.05, (double)st / steps);
                    if (nsc < csc || U(rng) < exp((csc - nsc) / temp)) { adj = move(nadj); w = move(nw); csc = nsc; }
                }
            }
        }
        cout << mname << ": evals=" << evals << " fails=" << fails << " min=" << fixed << setprecision(6) << best << endl;
        if (!badj.empty()) print_case("  best:", bn, badj, bw, best);
    }

    // 3. CL_Avg_Emax & CL_Avg_Dmax on sf+indom-free with w > 0
    cout << "\n=== 3. CL_Avg_Emax & CL_Avg_Dmax on sf+indom-free with w>0 ===" << endl;
    for (int mode : {3, 4}) {
        const char* mname = (mode == 3) ? "CL_Avg_Emax(sf+indom+w>0)" : "CL_Avg_Dmax(sf+indom+w>0)";
        double best = 1e9; int bn = 0, evals = 0, fails = 0;
        vector<int> badj; vector<double> bw;
        for (int n : {6, 7, 8, 9, 10}) {
            for (int r = 0; r < 14; ++r) {
                vector<int> adj(n, 0);
                for (int i = 0; i < n; ++i) adj[i] |= (1 << ((i + 1) % n));
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (!((adj[u] >> v) & 1) && !((adj[v] >> u) & 1) && U(rng) < 0.6) {
                            if (U(rng) < 0.5) adj[u] |= (1 << v); else adj[v] |= (1 << u);
                        }
                vector<double> w(n, 1.0 / n);
                double csc = 2.0;
                for (int st = 0; st < 300; ++st) {
                    auto nadj = adj; auto nw = w;
                    int mv = rng() % 3;
                    if (mv != 1) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) {
                            int s = (((nadj[u] >> v) & 1) ? 1 : 0) + (((nadj[v] >> u) & 1) ? 2 : 0);
                            int ns = (s + 1 + (rng() % 2)) % 3;
                            nadj[u] &= ~(1 << v); nadj[v] &= ~(1 << u);
                            if (ns == 1) nadj[u] |= (1 << v);
                            else if (ns == 2) nadj[v] |= (1 << u);
                        }
                    }
                    if (mv != 0) {
                        int i = rng() % n;
                        nw[i] = max(0.002, nw[i] + (U(rng) - 0.5) * 0.25);
                        double s = accumulate(nw.begin(), nw.end(), 0.0);
                        for (double& x : nw) x /= s;
                    }
                    if (!is_source_free(n, nadj) || !is_indom_free(n, nadj)) continue;
                    bool ok;
                    double nsc = eval_metric(n, nadj, nw, mode, ok);
                    if (!ok) continue;
                    evals++;
                    if (nsc < 0.5 - 1e-6) fails++;
                    if (nsc < best) { best = nsc; bn = n; badj = nadj; bw = nw; }
                    double temp = 0.025 * pow(0.05, (double)st / 300);
                    if (nsc < csc || U(rng) < exp((csc - nsc) / temp)) { adj = move(nadj); w = move(nw); csc = nsc; }
                }
            }
        }
        cout << mname << ": evals=" << evals << " fails=" << fails << " min=" << fixed << setprecision(6) << best << endl;
        if (!badj.empty()) print_case("  best:", bn, badj, bw, best);
    }

    return 0;
}
