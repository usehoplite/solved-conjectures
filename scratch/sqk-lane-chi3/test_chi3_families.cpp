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
    if (fabs(max_f_cov - val) > 1e-5) {
        return {val, f, false};
    }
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
    uint32_t out_cl(uint32_t S) const {
        uint32_t res = S;
        uint32_t t = S;
        while (t) {
            int u = __builtin_ctz(t);
            res |= out[u];
            t &= t - 1;
        }
        return res;
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0;
        uint32_t t = S;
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
            uint32_t sources = 0;
            uint32_t t = rem;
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
        uint32_t rem = S;
        uint32_t K = 0;
        while (rem) {
            uint32_t sources = 0;
            uint32_t t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                if ((in[u] & rem) == 0) sources |= (1u << u);
                t &= t - 1;
            }
            if (!sources) {
                cerr << "ERROR: kernel_acyclic called on non-acyclic set!\n";
                exit(1);
            }
            K |= sources;
            rem &= ~out_cl(sources);
        }
        return K;
    }
    bool is_qk(uint32_t Q, uint32_t sub = 0) const {
        if (sub == 0) sub = (1u << n) - 1u;
        if ((Q & ~sub) != 0) return false;
        uint32_t t = Q;
        while (t) {
            int u = __builtin_ctz(t);
            if (out[u] & Q) return false;
            t &= t - 1;
        }
        uint32_t c1 = out_cl(Q) & sub;
        uint32_t c2 = out_cl(c1) & sub;
        return c2 == sub;
    }
    vector<uint32_t> all_qks(uint32_t sub) const {
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((sub >> i) & 1u) verts.push_back(i);
        vector<uint32_t> res;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forbidden) {
            if (idx == (int)verts.size()) {
                uint32_t c1 = out_cl(Q) & sub;
                uint32_t c2 = out_cl(c1) & sub;
                if (c2 == sub) res.push_back(Q);
                return;
            }
            int v = verts[idx];
            dfs(idx + 1, Q, forbidden);
            if (!((forbidden >> v) & 1u)) {
                dfs(idx + 1, Q | (1u << v), forbidden | out[v] | in[v]);
            }
        };
        dfs(0, 0, 0);
        return res;
    }
};

vector<uint32_t> family_6perm(const Digraph& D, array<uint32_t, 3> A) {
    vector<uint32_t> res;
    array<int, 3> p = {0, 1, 2};
    uint32_t all = (1u << D.n) - 1u;
    do {
        int i = p[0], j = p[1], k = p[2];
        uint32_t Hi = all & ~D.out_cl(A[i]);
        uint32_t J = Hi & A[j];
        uint32_t R = Hi & ~D.out_cl(J);
        uint32_t Kk = D.kernel_acyclic(R);
        uint32_t Jp = J & ~D.out_nb(Kk);
        uint32_t Kj = D.kernel_acyclic(Jp);
        uint32_t Qij = Kk | Kj;
        uint32_t Aip = A[i] & ~D.out_nb(Qij);
        uint32_t Ki = D.kernel_acyclic(Aip);
        uint32_t Q = Qij | Ki;
        assert(D.is_qk(Q));
        res.push_back(Q);
    } while (next_permutation(p.begin(), p.end()));
    return res;
}

vector<uint32_t> family_all_Hi_lifts(const Digraph& D, array<uint32_t, 3> A) {
    vector<uint32_t> res;
    uint32_t all = (1u << D.n) - 1u;
    for (int i = 0; i < 3; ++i) {
        uint32_t Hi = all & ~D.out_cl(A[i]);
        auto qks = D.all_qks(Hi);
        for (uint32_t Qi : qks) {
            uint32_t Aip = A[i] & ~D.out_nb(Qi);
            uint32_t Ki = D.kernel_acyclic(Aip);
            uint32_t Q = Qi | Ki;
            assert(D.is_qk(Q));
            res.push_back(Q);
        }
    }
    return res;
}

vector<uint32_t> family_1shift_6perm(const Digraph& D, array<uint32_t, 3> A) {
    vector<uint32_t> res = family_6perm(D, A);
    for (int i = 0; i < 3; ++i) {
        uint32_t t = A[i];
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            for (int j = 0; j < 3; ++j) {
                if (i == j) continue;
                uint32_t Aj_new = A[j] | (1u << v);
                if (D.is_acyclic(Aj_new)) {
                    auto A2 = A;
                    A2[i] &= ~(1u << v);
                    A2[j] = Aj_new;
                    auto q = family_6perm(D, A2);
                    res.insert(res.end(), q.begin(), q.end());
                }
            }
        }
    }
    return res;
}

vector<uint32_t> family_max_acyc(const Digraph& D) {
    vector<uint32_t> res;
    int n = D.n;
    function<void(int, uint32_t)> dfs = [&](int idx, uint32_t S) {
        if (idx == n) {
            for (int v = 0; v < n; ++v) {
                if (!((S >> v) & 1u) && D.is_acyclic(S | (1u << v))) return;
            }
            uint32_t K = D.kernel_acyclic(S);
            assert(D.is_qk(K));
            res.push_back(K);
            return;
        }
        if (D.is_acyclic(S | (1u << idx))) {
            dfs(idx + 1, S | (1u << idx));
        }
        dfs(idx + 1, S);
    };
    dfs(0, 0);
    return res;
}

double eval_family(const Digraph& D, const vector<uint32_t>& qks) {
    vector<uint32_t> cov;
    cov.reserve(qks.size());
    for (uint32_t Q : qks) cov.push_back(D.out_cl(Q));
    auto res = solve_lqk_lp(D.n, cov);
    if (!res.ok) return -1.0;
    return res.val;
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

bool find_3acyc(const Digraph& D, array<uint32_t, 3>& A) {
    A = {0, 0, 0};
    function<bool(int)> dfs = [&](int v) {
        if (v == D.n) return true;
        for (int c = 0; c < 3; ++c) {
            if (D.is_acyclic(A[c] | (1u << v))) {
                A[c] |= (1u << v);
                if (dfs(v + 1)) return true;
                A[c] &= ~(1u << v);
            }
            if (A[c] == 0) break;
        }
        return false;
    };
    return dfs(0);
}

int main() {
    cout << fixed << setprecision(6);

    {
        Digraph P7 = paley(7);
        array<uint32_t, 3> A = {0b0000111, 0b0111000, 0b1000000};
        auto f1 = family_6perm(P7, A);
        auto f2 = family_all_Hi_lifts(P7, A);
        auto f3 = family_1shift_6perm(P7, A);
        auto f4 = family_max_acyc(P7);
        cout << "Paley_7 (partition {0,1,2},{3,4,5},{6}):\n";
        cout << "  F1 (6-perm):      val = " << eval_family(P7, f1) << " (|F|=" << f1.size() << ")\n";
        cout << "  F2 (all H_i):     val = " << eval_family(P7, f2) << " (|F|=" << f2.size() << ")\n";
        cout << "  F3 (1-shift 6p):  val = " << eval_family(P7, f3) << " (|F|=" << f3.size() << ")\n";
        cout << "  F4 (max-acyc):    val = " << eval_family(P7, f4) << " (|F|=" << f4.size() << ")\n";
    }

    {
        Digraph P11 = paley(11);
        array<uint32_t, 3> A;
        bool has3 = find_3acyc(P11, A);
        cout << "Paley_11 has 3-acyclic partition? " << (has3 ? "YES" : "NO") << "\n";
        if (has3) {
            auto f1 = family_6perm(P11, A);
            auto f2 = family_all_Hi_lifts(P11, A);
            auto f3 = family_1shift_6perm(P11, A);
            auto f4 = family_max_acyc(P11);
            cout << "  F1 (6-perm):      val = " << eval_family(P11, f1) << " (|F|=" << f1.size() << ")\n";
            cout << "  F2 (all H_i):     val = " << eval_family(P11, f2) << " (|F|=" << f2.size() << ")\n";
            cout << "  F3 (1-shift 6p):  val = " << eval_family(P11, f3) << " (|F|=" << f3.size() << ")\n";
            cout << "  F4 (max-acyc):    val = " << eval_family(P11, f4) << " (|F|=" << f4.size() << ")\n";
        }
    }

    mt19937 rng(42);
    for (int allow2 : {0, 1}) {
        cout << "\n=== Random 3-acyclic digraphs (allow_2cycles=" << allow2 << ") ===\n";
        double min_f1 = 1, min_f2 = 1, min_f3 = 1, min_f4 = 1;
        int fail_f1 = 0, fail_f2 = 0, fail_f3 = 0, fail_f4 = 0, total = 0;
        for (int n : {7, 8, 9, 10, 11, 12}) {
            for (int trial = 0; trial < 200; ++trial) {
                Digraph D(n);
                array<uint32_t, 3> A = {0, 0, 0};
                vector<int> part(n);
                for (int v = 0; v < n; ++v) {
                    int c = v % 3;
                    part[v] = c;
                    A[c] |= (1u << v);
                }
                double p_in = uniform_real_distribution<double>(0.3, 1.0)(rng);
                double p_cross = uniform_real_distribution<double>(0.4, 1.0)(rng);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (part[u] == part[v]) {
                            if (uniform_real_distribution<double>(0, 1)(rng) < p_in)
                                D.add_arc(u, v);
                        } else {
                            if (allow2) {
                                if (uniform_real_distribution<double>(0, 1)(rng) < p_cross * 0.5) D.add_arc(u, v);
                                if (uniform_real_distribution<double>(0, 1)(rng) < p_cross * 0.5) D.add_arc(v, u);
                            } else {
                                if (uniform_real_distribution<double>(0, 1)(rng) < p_cross) {
                                    if (rng() & 1) D.add_arc(u, v);
                                    else D.add_arc(v, u);
                                }
                            }
                        }
                    }
                }
                double v1 = eval_family(D, family_6perm(D, A));
                double v2 = eval_family(D, family_all_Hi_lifts(D, A));
                double v3 = eval_family(D, family_1shift_6perm(D, A));
                double v4 = (n <= 10) ? eval_family(D, family_max_acyc(D)) : 1.0;
                min_f1 = min(min_f1, v1);
                min_f2 = min(min_f2, v2);
                min_f3 = min(min_f3, v3);
                if (n <= 10) min_f4 = min(min_f4, v4);
                if (v1 < 0.5 - 1e-7) fail_f1++;
                if (v2 < 0.5 - 1e-7) fail_f2++;
                if (v3 < 0.5 - 1e-7) fail_f3++;
                if (n <= 10 && v4 < 0.5 - 1e-7) fail_f4++;
                total++;
            }
        }
        cout << "Total=" << total << "\n";
        cout << "  F1 (6-perm):      min=" << min_f1 << " fails=" << fail_f1 << "\n";
        cout << "  F2 (all H_i):     min=" << min_f2 << " fails=" << fail_f2 << "\n";
        cout << "  F3 (1-shift 6p):  min=" << min_f3 << " fails=" << fail_f3 << "\n";
        cout << "  F4 (max-acyc<=10):min=" << min_f4 << " fails=" << fail_f4 << "\n";
    }
    return 0;
}
