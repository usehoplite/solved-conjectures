#include <bits/stdc++.h>
using namespace std;

struct LPResult {
    double val;
    vector<double> f;
    bool ok;
};

LPResult solve_lqk_lp(int n, const vector<uint32_t>& cov_masks) {
    vector<uint32_t> masks = cov_masks;
    sort(masks.begin(), masks.end());
    masks.erase(unique(masks.begin(), masks.end()), masks.end());
    vector<uint32_t> maximal;
    for (size_t i = 0; i < masks.size(); ++i) {
        bool dom = false;
        for (size_t j = 0; j < masks.size(); ++j) {
            if (i != j && (masks[i] & masks[j]) == masks[i]) {
                dom = true;
                break;
            }
        }
        if (!dom) maximal.push_back(masks[i]);
    }
    int m = (int)maximal.size();
    if (m == 0) return {0.0, vector<double>(n, 1.0/n), true};

    uint32_t union_all = 0;
    for (uint32_t mk : maximal) union_all |= mk;
    if (union_all != ((1u << n) - 1u)) {
        vector<double> f(n, 0.0);
        for (int v = 0; v < n; ++v) if (!((union_all >> v) & 1u)) { f[v] = 1.0; break; }
        return {0.0, f, true};
    }

    int cols = m + 2 * n;
    vector<vector<double>> tab(n + 1, vector<double>(cols + 1, 0.0));
    vector<int> basis(n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) {
            if ((maximal[j] >> i) & 1u) tab[i][j] = 1.0;
        }
        tab[i][m + i] = -1.0;
        tab[i][m + n + i] = 1.0;
        tab[i][cols] = 1.0;
        basis[i] = m + n + i;
    }

    auto pivot = [&](int r, int c) {
        double inv = 1.0 / tab[r][c];
        for (int j = 0; j <= cols; ++j) tab[r][j] *= inv;
        for (int i = 0; i <= n; ++i) {
            if (i == r) continue;
            double factor = tab[i][c];
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= cols; ++j) tab[i][j] -= factor * tab[r][j];
        }
        basis[r] = c;
    };

    auto run_simplex = [&](int max_col) -> bool {
        for (int iter = 0; iter < 50000; ++iter) {
            int c = -1;
            double best = -1e-9;
            for (int j = 0; j < max_col; ++j) {
                if (tab[n][j] < best) {
                    best = tab[n][j];
                    c = j;
                }
            }
            if (c == -1) return true;
            int r = -1;
            double min_ratio = 1e300;
            for (int i = 0; i < n; ++i) {
                if (tab[i][c] > 1e-11) {
                    double ratio = tab[i][cols] / tab[i][c];
                    if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && basis[i] < basis[r])) {
                        min_ratio = ratio;
                        r = i;
                    }
                }
            }
            if (r == -1) return false;
            pivot(r, c);
        }
        return false;
    };

    for (int j = 0; j <= cols; ++j) tab[n][j] = 0.0;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= cols; ++j) tab[n][j] -= tab[i][j];
    }
    for (int i = 0; i < n; ++i) tab[n][m + n + i] = 0.0;
    if (!run_simplex(cols)) return {-1.0, {}, false};
    if (tab[n][cols] < -1e-6) return {-1.0, {}, false};

    for (int i = 0; i < n; ++i) {
        if (basis[i] >= m + n) {
            int c = -1;
            for (int j = 0; j < m + n; ++j) {
                if (fabs(tab[i][j]) > 1e-9) { c = j; break; }
            }
            if (c != -1) pivot(i, c);
        }
    }

    for (int j = 0; j <= cols; ++j) tab[n][j] = 0.0;
    for (int j = 0; j < m; ++j) tab[n][j] = 1.0;
    for (int i = 0; i < n; ++i) {
        int b = basis[i];
        double cb = (b < m) ? 1.0 : 0.0;
        if (cb != 0.0) {
            for (int j = 0; j <= cols; ++j) tab[n][j] -= cb * tab[i][j];
        }
    }
    if (!run_simplex(m + n)) return {-1.0, {}, false};

    double sum_y = -tab[n][cols];
    double val = (sum_y > 1e-12) ? (1.0 / sum_y) : 0.0;
    vector<double> f(n, 0.0);
    double sum_x = 0.0;
    for (int i = 0; i < n; ++i) {
        f[i] = max(0.0, tab[n][m + i]);
        sum_x += f[i];
    }
    if (sum_x > 1e-12) {
        for (int i = 0; i < n; ++i) f[i] /= sum_x;
    }
    double max_f_cov = 0.0;
    for (uint32_t mk : maximal) {
        double s = 0.0;
        for (int i = 0; i < n; ++i) if ((mk >> i) & 1u) s += f[i];
        max_f_cov = max(max_f_cov, s);
    }
    if (fabs(max_f_cov - val) > 1e-5) return {val, f, false};
    return {val, f, true};
}

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t out_cl(uint32_t S) const {
        uint32_t res = S, t = S;
        while (t) {
            int u = __builtin_ctz(t);
            res |= out[u];
            t &= t - 1;
        }
        return res;
    }
    bool is_acyclic(uint32_t S) const {
        uint32_t rem = S;
        while (rem) {
            uint32_t sources = 0, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                if ((in[u] & rem) == 0) sources |= (1u << u);
                t &= t - 1;
            }
            if (!sources) return false;
            rem &= ~sources;
        }
        return true;
    }
    uint32_t kernel_acyclic(uint32_t S) const {
        uint32_t rem = S, K = 0;
        while (rem) {
            uint32_t sources = 0, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                if ((in[u] & rem) == 0) sources |= (1u << u);
                t &= t - 1;
            }
            K |= sources;
            rem &= ~out_cl(sources);
        }
        return K;
    }
    vector<uint32_t> all_max_acyc() const {
        vector<uint32_t> res;
        function<void(int, uint32_t)> dfs = [&](int idx, uint32_t S) {
            if (idx == n) {
                for (int v = 0; v < n; ++v) {
                    if (!((S >> v) & 1u) && is_acyclic(S | (1u << v))) return;
                }
                res.push_back(S);
                return;
            }
            if (is_acyclic(S | (1u << idx))) {
                dfs(idx + 1, S | (1u << idx));
            }
            dfs(idx + 1, S);
        };
        dfs(0, 0);
        return res;
    }
};

void test_max_weight_acyc(const Digraph& D, const string& name, mt19937& rng, int trials = 2000) {
    auto max_sets = D.all_max_acyc();
    vector<uint32_t> cov_masks;
    cov_masks.reserve(max_sets.size());
    for (uint32_t S : max_sets) cov_masks.push_back(D.out_cl(D.kernel_acyclic(S)));
    auto lp = solve_lqk_lp(D.n, cov_masks);

    double worst = 1.0;
    vector<double> worst_f;
    uint32_t worst_S = 0;
    auto check_f = [&](const vector<double>& f) {
        double best_w = -1.0;
        vector<int> best_idxs;
        for (int i = 0; i < (int)max_sets.size(); ++i) {
            double w = 0.0;
            uint32_t t = max_sets[i];
            while (t) { w += f[__builtin_ctz(t)]; t &= t - 1; }
            if (w > best_w + 1e-12) {
                best_w = w;
                best_idxs.clear();
                best_idxs.push_back(i);
            } else if (fabs(w - best_w) <= 1e-12) {
                best_idxs.push_back(i);
            }
        }
        for (int idx : best_idxs) {
            double c = 0.0;
            uint32_t t = cov_masks[idx];
            while (t) { c += f[__builtin_ctz(t)]; t &= t - 1; }
            if (c < worst) {
                worst = c;
                worst_f = f;
                worst_S = max_sets[idx];
            }
        }
    };
    check_f(lp.f);
    vector<double> unif(D.n, 1.0 / D.n);
    check_f(unif);
    exponential_distribution<double> exp_d(1.0);
    for (int t = 0; t < trials; ++t) {
        vector<double> f(D.n);
        double s = 0;
        for (int i = 0; i < D.n; ++i) { f[i] = exp_d(rng); s += f[i]; }
        for (int i = 0; i < D.n; ++i) f[i] /= s;
        check_f(f);
    }
    cout << name << ": val(Q_maxAcyc)=" << lp.val << "  worst f(N^+[K(S*)])=" << worst << "\n";
    if (worst < 0.5 - 1e-6) {
        cout << "  -> COUNTEREXAMPLE to K(S*)! S*=" << worst_S << " f=[";
        for (double x : worst_f) cout << x << " ";
        cout << "]\n";
    }
}

Digraph paley(int p) {
    Digraph D(p);
    vector<bool> qr(p, false);
    for (int x = 1; x < p; ++x) qr[(x * x) % p] = true;
    for (int u = 0; u < p; ++u)
        for (int v = 0; v < p; ++v)
            if (u != v && qr[(v - u + p) % p]) D.add_arc(u, v);
    return D;
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(12345);

    test_max_weight_acyc(paley(7), "Paley_7", rng, 5000);

    cout << "\n=== SA minimizing val(Q_maxAcyc) on chi_vec <= 3 digraphs ===\n";
    for (int n : {7, 8, 9, 10, 11}) {
        double global_min = 1.0;
        Digraph best_D(n);
        for (int restart = 0; restart < 10; ++restart) {
            vector<int> part(n);
            for (int v = 0; v < n; ++v) part[v] = v % 3;
            Digraph D(n);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (part[u] == part[v]) {
                        D.add_arc(u, v);
                    } else {
                        if (rng() & 1) D.add_arc(u, v);
                        else D.add_arc(v, u);
                    }
                }
            }
            auto eval = [&](const Digraph& G) {
                auto ms = G.all_max_acyc();
                vector<uint32_t> cov;
                cov.reserve(ms.size());
                for (uint32_t S : ms) cov.push_back(G.out_cl(G.kernel_acyclic(S)));
                auto r = solve_lqk_lp(G.n, cov);
                return r.ok ? r.val : 1.0;
            };
            double cur = eval(D);
            for (int step = 0; step < 300; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u > v) swap(u, v);
                Digraph D2 = D;
                if (part[u] == part[v]) {
                    if (D2.has_arc(u, v)) D2.del_arc(u, v);
                    else D2.add_arc(u, v);
                } else {
                    int mode = rng() % 3;
                    if (mode == 0) { D2.del_arc(u, v); D2.del_arc(v, u); D2.add_arc(u, v); }
                    else if (mode == 1) { D2.del_arc(u, v); D2.del_arc(v, u); D2.add_arc(v, u); }
                    else { D2.del_arc(u, v); D2.del_arc(v, u); }
                }
                double nxt = eval(D2);
                double T = 0.05 * pow(0.01, (double)step / 300.0);
                if (nxt <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / T)) {
                    D = D2;
                    cur = nxt;
                    if (cur < global_min) {
                        global_min = cur;
                        best_D = D;
                    }
                }
            }
        }
        cout << "n=" << n << ": min val(Q_maxAcyc) = " << global_min << "\n";
        test_max_weight_acyc(best_D, "  best_D(n=" + to_string(n) + ")", rng, 3000);
    }
    return 0;
}
