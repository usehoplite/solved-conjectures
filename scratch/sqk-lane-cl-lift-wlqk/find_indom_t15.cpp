#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

static bool is_source_free(int n, const vector<int>& adj) {
    for (int v = 0; v < n; ++v) {
        bool has_in = false;
        for (int u = 0; u < n; ++u) if ((adj[u] >> v) & 1) { has_in = true; break; }
        if (!has_in) return false;
    }
    return true;
}

static bool is_indom_free(int n, const vector<int>& adj) {
    int in_m[24] = {0};
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if ((adj[u] >> v) & 1) in_m[v] |= (1 << u);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (u != v && ((adj[u] >> v) & 1) && ((in_m[u] & ~in_m[v]) == 0)) return false;
    return true;
}

static double solve_wlqk_val(int k, const vector<int>& cov_masks) {
    int mq = (int)cov_masks.size();
    if (mq == 0) return 0.0;
    if (k == 0) return 1.0;
    int ucov = 0;
    for (int cm : cov_masks) ucov |= cm;
    if (ucov != (1 << k) - 1) return 0.0;

    int n_vars = mq + 1, n_ge = k, m = k + 1, total_orig = n_vars + n_ge, n_tot = total_orig + m;
    vector<vector<double>> tab(m, vector<double>(n_tot + 1, 0.0));
    for (int i = 0; i < k; ++i) {
        for (int q = 0; q < mq; ++q)
            if ((cov_masks[q] >> i) & 1) tab[i][q] = 1.0;
        tab[i][mq] = -1.0;
        tab[i][n_vars + i] = -1.0;
        tab[i][total_orig + i] = 1.0;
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

static pair<double, double> eval_tourn_bad_wlqk(int n, const vector<int>& adj, const vector<double>& w) {
    int full = (1 << n) - 1;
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
            int out2 = sub_out1[i];
            int tmp = sub_out1[i] ^ (1 << i);
            while (tmp) { int j = __builtin_ctz(tmp); out2 |= sub_out1[j]; tmp &= tmp - 1; }
            if (out2 == sub_full && wn[verts[i]] < 0.5 - 1e-9) bad_cov.push_back(sub_out1[i]);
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
    int n = 15;
    vector<int> seed_adj = {5438,5924,29680,26262,7586,13768,25499,8707,2696,23601,14788,239,27080,19219,3507};
    vector<double> seed_w = {0.04329,0.00001,0.14374,0.12468,0.00001,0.17172,0.07369,0.04839,0.00001,0.16120,0.01469,0.21861,0.00001,0.00001,0.00001};
    double sw0 = accumulate(seed_w.begin(), seed_w.end(), 0.0);
    for (double& x : seed_w) x /= sw0;

    for (int r = 0; r < 30; ++r) {
        auto adj = seed_adj;
        auto w = seed_w;
        auto cur = eval_tourn_bad_wlqk(n, adj, w);
        double csc = cur.first + 0.4 * cur.second;
        for (int st = 0; st < 400; ++st) {
            auto nadj = adj; auto nw = w;
            int u = rng() % n, v = rng() % n;
            if (u != v) {
                if ((nadj[u] >> v) & 1) { nadj[u] ^= (1 << v); nadj[v] |= (1 << u); }
                else { nadj[v] ^= (1 << u); nadj[u] |= (1 << v); }
            }
            if (rng() % 2 == 0) {
                int i = rng() % n;
                nw[i] = max(0.0001, nw[i] + (U(rng) - 0.5) * 0.15);
                double s = accumulate(nw.begin(), nw.end(), 0.0);
                for (double& x : nw) x /= s;
            }
            auto nev = eval_tourn_bad_wlqk(n, nadj, nw);
            if (nev.first >= 0.5 - 1e-7 && is_source_free(n, nadj) && is_indom_free(n, nadj)) {
                cout << "FOUND sf=1 indom=1 T15! min_bad_wlqk=" << fixed << setprecision(6) << nev.first << endl;
                cout << "adj=[";
                for (int i = 0; i < n; ++i) cout << (i ? "," : "") << nadj[i];
                cout << "]\nw=[";
                for (int i = 0; i < n; ++i) cout << (i ? "," : "") << setprecision(5) << nw[i];
                cout << "]" << endl;
                return 0;
            }
            double nsc = nev.first + 0.4 * nev.second + (is_indom_free(n, nadj) ? 0.05 : 0.0);
            double temp = 0.03 * pow(0.05, (double)st / 400);
            if (nsc > csc || U(rng) < exp((nsc - csc) / temp)) { adj = move(nadj); w = move(nw); csc = nsc; }
        }
    }
    cout << "Not found in 30 restarts." << endl;
    return 0;
}
