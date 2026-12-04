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

// Fast exact-enough LP for max t s.t. A mu >= t, sum mu = 1, mu >= 0
static double solve_wlqk_val(int k, const vector<int>& cov_masks) {
    int mq = (int)cov_masks.size();
    if (mq == 0) return 0.0;
    if (k == 0) return 1.0;
    int ucov = 0;
    for (int cm : cov_masks) ucov |= cm;
    if (ucov != (1 << k) - 1) return 0.0;

    int n_vars = mq + 1; // mu_0..mu_{mq-1}, t
    int n_ge = k;
    int m = k + 1;
    int total_orig = n_vars + n_ge;
    int n_tot = total_orig + m;

    vector<vector<double>> tab(m, vector<double>(n_tot + 1, 0.0));
    for (int i = 0; i < k; ++i) {
        for (int q = 0; q < mq; ++q)
            if ((cov_masks[q] >> i) & 1) tab[i][q] = 1.0;
        tab[i][mq] = -1.0;
        tab[i][n_vars + i] = -1.0;
        tab[i][total_orig + i] = 1.0;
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
    return obj2[total_orig];
}

// For tournaments, QKs of H_x are simply kings of H_x! Super fast!
static pair<double, double> eval_tourn_bad_wlqk(int n, const vector<int>& adj, const vector<double>& w) {
    int full = (1 << n) - 1;
    // Precompute w(N^+[v]) for each v
    double wn[24];
    for (int v = 0; v < n; ++v) {
        int m = adj[v] | (1 << v);
        double s = 0.0;
        for (int u = 0; u < n; ++u) if ((m >> u) & 1) s += w[u];
        wn[v] = s;
    }
    double min_v = 1e9, sum_v = 0.0;
    for (int x = 0; x < n; ++x) {
        int hx_mask = full & ~(adj[x] | (1 << x));
        vector<int> verts;
        int pos[24];
        for (int v = 0; v < n; ++v) {
            if ((hx_mask >> v) & 1) { pos[v] = (int)verts.size(); verts.push_back(v); }
            else pos[v] = -1;
        }
        int k = (int)verts.size();
        if (k == 0) { min_v = 0.0; continue; }
        int sub_full = (1 << k) - 1;
        int sub_out1[24];
        for (int i = 0; i < k; ++i) {
            int m = adj[verts[i]] & hx_mask;
            int sm = (1 << i);
            while (m) { int v = __builtin_ctz(m); sm |= (1 << pos[v]); m &= m - 1; }
            sub_out1[i] = sm;
        }
        vector<int> bad_cov;
        for (int i = 0; i < k; ++i) {
            // Check if i is a king in sub
            int out2 = sub_out1[i];
            int tmp = sub_out1[i] ^ (1 << i);
            while (tmp) { int j = __builtin_ctz(tmp); out2 |= sub_out1[j]; tmp &= tmp - 1; }
            if (out2 == sub_full) {
                if (wn[verts[i]] < 0.5 - 1e-9) bad_cov.push_back(sub_out1[i]);
            }
        }
        double vx = solve_wlqk_val(k, bad_cov);
        min_v = min(min_v, vx);
        sum_v += vx;
    }
    return {min_v, sum_v / n};
}

int main() {
    mt19937_64 rng(20261204);
    uniform_real_distribution<double> U(0.0, 1.0);

    // Seed from T15
    vector<int> seed_adj = {29992,5925,9201,26502,11659,9432,29467,28739,20128,23729,22724,4335,8508,3842,14390};
    vector<double> seed_w = {0.03945,0,0.07969,0.1424,0,0.1857,0.08732,0.06202,0,0.1534,0.01751,0.2137,0,0,0.01884};
    double sw0 = accumulate(seed_w.begin(), seed_w.end(), 0.0);
    for (double& x : seed_w) x /= sw0;

    for (int n : {15, 17}) {
        double best_min = -1.0;
        vector<int> badj; vector<double> bw;
        int evals = 0, hits = 0;
        int restarts = (n == 15) ? 40 : 25;
        int steps = 600;
        for (int r = 0; r < restarts; ++r) {
            vector<int> adj(n, 0);
            vector<double> w(n, 0.0);
            if (n == 15 && r < 20) {
                adj = seed_adj; w = seed_w;
            } else {
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (U(rng) < 0.5) adj[u] |= (1 << v); else adj[v] |= (1 << u);
                double sw = 0;
                for (int i = 0; i < n; ++i) { w[i] = -log(max(1e-9, U(rng))); sw += w[i]; }
                for (double& x : w) x /= sw;
            }
            auto cur = eval_tourn_bad_wlqk(n, adj, w);
            double csc = cur.first + 0.4 * cur.second;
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
                    nw[i] = max(0.0, nw[i] + (U(rng) - 0.5) * 0.25);
                    double s = accumulate(nw.begin(), nw.end(), 0.0);
                    if (s < 1e-9) nw.assign(n, 1.0 / n); else for (double& x : nw) x /= s;
                }
                auto nev = eval_tourn_bad_wlqk(n, nadj, nw);
                evals++;
                if (nev.first >= 0.5 - 1e-7) hits++;
                if (nev.first > best_min) { best_min = nev.first; badj = nadj; bw = nw; }
                double nsc = nev.first + 0.4 * nev.second;
                double temp = 0.04 * pow(0.05, (double)st / steps);
                if (nsc > csc || U(rng) < exp((nsc - csc) / temp)) { adj = move(nadj); w = move(nw); csc = nsc; }
            }
        }
        cout << "n=" << n << ": evals=" << evals << " hits(>=0.5)=" << hits
             << " max_min_bad_wlqk=" << fixed << setprecision(6) << best_min << endl;
        if (!badj.empty()) {
            cout << "  best adj=[";
            for (int i = 0; i < n; ++i) cout << (i ? "," : "") << badj[i];
            cout << "] w=[";
            for (int i = 0; i < n; ++i) cout << (i ? "," : "") << setprecision(5) << bw[i];
            cout << "]" << endl;
        }
    }
    return 0;
}
