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

// Solve max t s.t. A * mu >= t * 1, sum(mu) = 1, mu >= 0
// Equivalently min -t s.t. A * mu - t * 1 >= 0, sum(mu) = 1, mu >= 0, t >= 0
static double solve_wlqk_val(int k, const vector<int>& cov_masks) {
    int mq = (int)cov_masks.size();
    if (mq == 0) return 0.0;
    if (k == 0) return 1.0;

    // Variables: mu_0..mu_{mq-1}, t (col mq), surplus s_0..s_{k-1} (cols mq+1..mq+k)
    // Constraints:
    //   i = 0..k-1: sum_q A_{iq} mu_q - t - s_i = 0   (or flip sign? RHS is 0!)
    //   row k:      sum_q mu_q = 1
    // Wait: with RHS=0, Phase 1 is trivial if we add artificials, or even simpler:
    // Dual LP: min_{y in Delta_k} max_q sum_i y_i A_{iq}
    // Wait: primal with t <= 1 is super small! Let's use standard two-phase simplex.
    int n_vars = mq + 1; // mu_0..mu_{mq-1}, t
    int n_ge = k;
    int m = k + 1;
    int total_orig = n_vars + n_ge;
    int n_tot = total_orig + m;

    vector<vector<double>> tab(m, vector<double>(n_tot + 1, 0.0));
    for (int i = 0; i < k; ++i) {
        for (int q = 0; q < mq; ++q)
            if ((cov_masks[q] >> i) & 1) tab[i][q] = 1.0;
        tab[i][mq] = -1.0;       // -t
        tab[i][n_vars + i] = -1.0; // -s_i
        tab[i][total_orig + i] = 1.0; // artificial
        tab[i][n_tot] = 0.0;
    }
    for (int q = 0; q < mq; ++q) tab[k][q] = 1.0;
    tab[k][total_orig + k] = 1.0;
    tab[k][n_tot] = 1.0;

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

    if (!run_simplex(tab, obj, basis, n_tot)) return -1.0;
    if (-obj[n_tot] > 1e-7) return -1.0;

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
    // Minimize -t (col mq)
    vector<double> c_full(total_orig, 0.0);
    c_full[mq] = -1.0;
    vector<double> obj2(total_orig + 1, 0.0);
    obj2[mq] = -1.0;
    for (int i = 0; i < m2; ++i) {
        double cb = c_full[basis2[i]];
        if (fabs(cb) > 1e-13)
            for (int j = 0; j <= total_orig; ++j) obj2[j] -= cb * tab2[i][j];
    }
    if (!run_simplex(tab2, obj2, basis2, total_orig)) return -1.0;
    return obj2[total_orig]; // since min(-t) = -obj2[rhs], t = obj2[rhs]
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

// Compute min_{x in V} val_WLQK(H_x, Q_bad_x(H, w))
// Also compute avg_bad = (1/n) sum_x val_WLQK(H_x, Q_bad_x) as smooth guide for SA!
static pair<double, double> eval_bad_wlqk(int n, const vector<int>& adj, const vector<double>& w, bool& ok) {
    ok = true;
    int full = (1 << n) - 1;
    int in_m[20] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1) in_m[v] |= (1 << u);

    double min_v = 1e9, sum_v = 0.0;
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
            // L_x(empty) = {x} covers all of V, weight 1 >= 1/2, so Q_bad is empty!
            min_v = 0.0;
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
        if (mq == 0 || mq > 220) { ok = false; return {0.0, 0.0}; }

        vector<int> bad_cov;
        for (int q = 0; q < mq; ++q) {
            int sq = sub_qks[q];
            int oq = 0;
            for (int i = 0; i < k; ++i) if ((sq >> i) & 1) oq |= (1 << verts[i]);
            bool hit = (oq & in_m[x]) != 0;
            int lifted = hit ? oq : (oq | (1 << x));
            int lcov = closed_out(adj, lifted);
            double lv = 0.0;
            for (int v = 0; v < n; ++v) if ((lcov >> v) & 1) lv += w[v];
            if (lv < 0.5 - 1e-9) {
                bad_cov.push_back(closed_out(sub_adj, sq));
            }
        }
        double vx = bad_cov.empty() ? 0.0 : solve_wlqk_val(k, bad_cov);
        if (vx < -0.5) { ok = false; return {0.0, 0.0}; }
        min_v = min(min_v, vx);
        sum_v += vx;
    }
    return {min_v, sum_v / n};
}

static void print_case(const string& tag, int n, const vector<int>& adj, const vector<double>& w, double score) {
    cout << tag << " n=" << n << " sf=" << is_source_free(n, adj) << " indom=" << is_indom_free(n, adj)
         << " min_bad_wlqk=" << fixed << setprecision(6) << score << " adj=[";
    for (int i = 0; i < n; ++i) cout << (i ? "," : "") << adj[i];
    cout << "] w=[";
    for (int i = 0; i < n; ++i) cout << (i ? "," : "") << setprecision(4) << w[i];
    cout << "]" << endl;
}

int main() {
    mt19937_64 rng(77777);
    uniform_real_distribution<double> U(0.0, 1.0);

    for (int cls = 0; cls < 2; ++cls) {
        const char* cname = (cls == 0) ? "Tournaments (n=7..15)" : "General Digraphs (n=6..11)";
        cout << "=== ATTACKING BadWLQK < 1/2 on " << cname << " ===" << endl;
        double best_min = -1.0;
        int bn = 0, evals = 0, fails = 0;
        vector<int> badj; vector<double> bw;

        vector<int> ns = (cls == 0) ? vector<int>{7, 9, 11, 13, 15} : vector<int>{6, 7, 8, 9, 10, 11};
        for (int n : ns) {
            int restarts = (n <= 11) ? 18 : 8;
            int steps = (n <= 11) ? 300 : 120;
            for (int r = 0; r < restarts; ++r) {
                bool digon = (cls == 1 && r % 3 == 0);
                vector<int> adj(n, 0);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) {
                        if (cls == 0) {
                            if (U(rng) < 0.5) adj[u] |= (1 << v); else adj[v] |= (1 << u);
                        } else if (digon) {
                            if (U(rng) < 0.35) adj[u] |= (1 << v);
                            if (U(rng) < 0.35) adj[v] |= (1 << u);
                        } else if (U(rng) < 0.7) {
                            if (U(rng) < 0.5) adj[u] |= (1 << v); else adj[v] |= (1 << u);
                        }
                    }
                vector<double> w(n);
                double sw = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log(max(1e-9, U(rng))); sw += w[i]; }
                for (double& x : w) x /= sw;

                bool ok;
                auto cur = eval_bad_wlqk(n, adj, w, ok);
                double csc = ok ? (cur.first + 0.15 * cur.second) : -1.0;

                for (int st = 0; st < steps; ++st) {
                    auto nadj = adj; auto nw = w;
                    int mv = rng() % 3;
                    if (mv != 1) {
                        int u = rng() % n, v = rng() % n;
                        if (u != v) {
                            if (cls == 0) {
                                if ((nadj[u] >> v) & 1) { nadj[u] ^= (1 << v); nadj[v] |= (1 << u); }
                                else { nadj[v] ^= (1 << u); nadj[u] |= (1 << v); }
                            } else if (digon) {
                                nadj[u] ^= (1 << v);
                            } else {
                                int s = (((nadj[u] >> v) & 1) ? 1 : 0) + (((nadj[v] >> u) & 1) ? 2 : 0);
                                int ns2 = (s + 1 + (rng() % 2)) % 3;
                                nadj[u] &= ~(1 << v); nadj[v] &= ~(1 << u);
                                if (ns2 == 1) nadj[u] |= (1 << v);
                                else if (ns2 == 2) nadj[v] |= (1 << u);
                            }
                        }
                    }
                    if (mv != 0) {
                        int i = rng() % n;
                        nw[i] = max(0.0, nw[i] + (U(rng) - 0.5) * 0.3);
                        double s = accumulate(nw.begin(), nw.end(), 0.0);
                        if (s < 1e-9) nw.assign(n, 1.0 / n); else for (double& x : nw) x /= s;
                    }
                    auto nev = eval_bad_wlqk(n, nadj, nw, ok);
                    if (!ok) continue;
                    evals++;
                    if (nev.first >= 0.5 - 1e-6) fails++;
                    if (nev.first > best_min) { best_min = nev.first; bn = n; badj = nadj; bw = nw; }
                    double nsc = nev.first + 0.15 * nev.second;
                    double temp = 0.04 * pow(0.05, (double)st / steps);
                    if (nsc > csc || U(rng) < exp((nsc - csc) / temp)) { adj = move(nadj); w = move(nw); csc = nsc; }
                }
            }
        }
        cout << cname << ": evals=" << evals << " fails(>=0.5)=" << fails
             << " max_min_bad_wlqk=" << fixed << setprecision(6) << best_min << endl;
        if (!badj.empty()) print_case("  worst:", bn, badj, bw, best_min);
    }
    return 0;
}
