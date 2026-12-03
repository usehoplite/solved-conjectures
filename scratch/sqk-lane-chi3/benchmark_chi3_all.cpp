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
            if (i != j && (masks[i] & masks[j]) == masks[i]) { dom = true; break; }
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
        for (int j = 0; j < m; ++j) if ((maximal[j] >> i) & 1u) tab[i][j] = 1.0;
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
            int c = -1; double best = -1e-9;
            for (int j = 0; j < max_col; ++j) if (tab[n][j] < best) { best = tab[n][j]; c = j; }
            if (c == -1) return true;
            int r = -1; double mr = 1e300;
            for (int i = 0; i < n; ++i) {
                if (tab[i][c] > 1e-11) {
                    double ratio = tab[i][cols] / tab[i][c];
                    if (ratio < mr - 1e-12 || (fabs(ratio - mr) <= 1e-12 && basis[i] < basis[r])) {
                        mr = ratio; r = i;
                    }
                }
            }
            if (r == -1) return false;
            pivot(r, c);
        }
        return false;
    };
    for (int i = 0; i < n; ++i) for (int j = 0; j <= cols; ++j) tab[n][j] -= tab[i][j];
    for (int i = 0; i < n; ++i) tab[n][m + n + i] = 0.0;
    if (!run_simplex(cols) || tab[n][cols] < -1e-6) return {-1.0, {}, false};
    for (int i = 0; i < n; ++i) {
        if (basis[i] >= m + n) {
            for (int j = 0; j < m + n; ++j) if (fabs(tab[i][j]) > 1e-9) { pivot(i, j); break; }
        }
    }
    for (int j = 0; j <= cols; ++j) tab[n][j] = 0.0;
    for (int j = 0; j < m; ++j) tab[n][j] = 1.0;
    for (int i = 0; i < n; ++i) {
        if (basis[i] < m) for (int j = 0; j <= cols; ++j) tab[n][j] -= tab[i][j];
    }
    if (!run_simplex(m + n)) return {-1.0, {}, false};
    double sy = -tab[n][cols];
    double val = (sy > 1e-12) ? (1.0 / sy) : 0.0;
    vector<double> f(n, 0.0);
    double sx = 0;
    for (int i = 0; i < n; ++i) { f[i] = max(0.0, tab[n][m + i]); sx += f[i]; }
    if (sx > 1e-12) for (int i = 0; i < n; ++i) f[i] /= sx;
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
        uint32_t res = S, t = S;
        while (t) { res |= out[__builtin_ctz(t)]; t &= t - 1; }
        return res;
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0, t = S;
        while (t) { res |= out[__builtin_ctz(t)]; t &= t - 1; }
        return res;
    }
    bool is_acyclic(uint32_t S) const {
        uint32_t rem = S;
        while (rem) {
            uint32_t src = 0, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                if ((in[u] & rem) == 0) src |= (1u << u);
                t &= t - 1;
            }
            if (!src) return false;
            rem &= ~src;
        }
        return true;
    }
    uint32_t kernel_acyclic(uint32_t S) const {
        uint32_t rem = S, K = 0;
        while (rem) {
            uint32_t src = 0, t = rem;
            while (t) {
                int u = __builtin_ctz(t);
                if ((in[u] & rem) == 0) src |= (1u << u);
                t &= t - 1;
            }
            K |= src;
            rem &= ~out_cl(src);
        }
        return K;
    }
    vector<uint32_t> all_max_acyc() const {
        vector<uint32_t> res;
        function<void(int, uint32_t)> dfs = [&](int idx, uint32_t S) {
            if (idx == n) {
                for (int v = 0; v < n; ++v)
                    if (!((S >> v) & 1u) && is_acyclic(S | (1u << v))) return;
                res.push_back(S);
                return;
            }
            if (is_acyclic(S | (1u << idx))) dfs(idx + 1, S | (1u << idx));
            dfs(idx + 1, S);
        };
        dfs(0, 0);
        return res;
    }
    vector<uint32_t> all_qks(uint32_t sub) const {
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((sub >> i) & 1u) verts.push_back(i);
        vector<uint32_t> res;
        function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forb) {
            if (idx == (int)verts.size()) {
                uint32_t c1 = out_cl(Q) & sub;
                uint32_t c2 = out_cl(c1) & sub;
                if (c2 == sub) res.push_back(Q);
                return;
            }
            int v = verts[idx];
            dfs(idx + 1, Q, forb);
            if (!((forb >> v) & 1u)) dfs(idx + 1, Q | (1u << v), forb | out[v] | in[v]);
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
        res.push_back(Qij | Ki);
    } while (next_permutation(p.begin(), p.end()));
    return res;
}

vector<uint32_t> family_1shift_6perm(const Digraph& D, array<uint32_t, 3> A) {
    vector<uint32_t> res = family_6perm(D, A);
    for (int i = 0; i < 3; ++i) {
        uint32_t t = A[i];
        while (t) {
            int v = __builtin_ctz(t); t &= t - 1;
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

double eval_qks(const Digraph& D, const vector<uint32_t>& qks) {
    vector<uint32_t> cov;
    cov.reserve(qks.size());
    for (uint32_t Q : qks) cov.push_back(D.out_cl(Q));
    return solve_lqk_lp(D.n, cov).val;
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

Digraph induced(const Digraph& D, uint32_t sub) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((sub >> i) & 1u) verts.push_back(i);
    Digraph H(verts.size());
    for (int i = 0; i < (int)verts.size(); ++i)
        for (int j = 0; j < (int)verts.size(); ++j)
            if ((D.out[verts[i]] >> verts[j]) & 1u) H.add_arc(i, j);
    return H;
}

// Build undirected graphs: Grotzsch (n=11), Clebsch (n=16), KG(7,2) (n=21), M(Grotzsch) (n=23)
vector<pair<int,int>> grotzsch_edges() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; ++i) {
        e.push_back({i, (i+1)%5});
        e.push_back({5+i, (i+1)%5});
        e.push_back({5+i, (i+4)%5});
        e.push_back({10, 5+i});
    }
    return e;
}

vector<pair<int,int>> clebsch_edges() {
    // 16 vertices = Z_2^4, edges between u, v with Hamming weight(u^v) in {1, 4}
    vector<pair<int,int>> e;
    for (int u = 0; u < 16; ++u)
        for (int v = u + 1; v < 16; ++v) {
            int hw = __builtin_popcount(u ^ v);
            if (hw == 1 || hw == 4) e.push_back({u, v});
        }
    return e;
}

vector<pair<int,int>> kg72_edges() {
    vector<pair<int,int>> pairs;
    for (int a = 0; a < 7; ++a)
        for (int b = a + 1; b < 7; ++b)
            pairs.push_back({a, b});
    vector<pair<int,int>> e;
    for (int i = 0; i < 21; ++i)
        for (int j = i + 1; j < 21; ++j)
            if (pairs[i].first != pairs[j].first && pairs[i].first != pairs[j].second &&
                pairs[i].second != pairs[j].first && pairs[i].second != pairs[j].second)
                e.push_back({i, j});
    return e;
}

vector<pair<int,int>> mycielski_edges(int n, const vector<pair<int,int>>& e) {
    vector<pair<int,int>> ne = e;
    for (auto [u, v] : e) { ne.push_back({u, n + v}); ne.push_back({v, n + u}); }
    for (int i = 0; i < n; ++i) ne.push_back({2 * n, n + i});
    return ne;
}

int main() {
    cout << fixed << setprecision(6);

    // 1. Paley_11 induced subgraphs
    Digraph P11 = paley(11);
    {
        Digraph P10 = induced(P11, ((1u << 11) - 1u) ^ 1u);
        array<uint32_t, 3> A;
        bool ok10 = find_3acyc(P10, A);
        cout << "Paley_11 - v (n=10): chi_vec <= 3? " << (ok10 ? "YES" : "NO") << "\n";
        if (ok10) {
            auto ma = P10.all_max_acyc();
            vector<uint32_t> mk;
            for (uint32_t S : ma) mk.push_back(P10.kernel_acyclic(S));
            cout << "  F1(6p)=" << eval_qks(P10, family_6perm(P10, A))
                 << "  F3(1shift)=" << eval_qks(P10, family_1shift_6perm(P10, A))
                 << "  F4(maxAcyc)=" << eval_qks(P10, mk) << "\n";
        }
        // Paley_11 - 2 vertices (two non-isomorphic? No, Paley_11 is arc-transitive, so all 2-vertex deletions are isomorphic!)
        Digraph P9 = induced(P11, ((1u << 11) - 1u) ^ 3u);
        bool ok9 = find_3acyc(P9, A);
        cout << "Paley_11 - {u,v} (n=9): chi_vec <= 3? " << (ok9 ? "YES" : "NO") << "\n";
        if (ok9) {
            auto ma = P9.all_max_acyc();
            vector<uint32_t> mk;
            for (uint32_t S : ma) mk.push_back(P9.kernel_acyclic(S));
            cout << "  F1(6p)=" << eval_qks(P9, family_6perm(P9, A))
                 << "  F3(1shift)=" << eval_qks(P9, family_1shift_6perm(P9, A))
                 << "  F4(maxAcyc)=" << eval_qks(P9, mk) << "\n";
        }
    }

    // 2. Test F1, F3 on random orientations of Grotzsch (11), Clebsch (16), KG(7,2) (21), M(Grotzsch) (23)
    mt19937 rng(2026);
    auto test_named = [&](const string& name, int n, const vector<pair<int,int>>& edges, int trials) {
        double min_f1 = 1.0, min_f3 = 1.0;
        int f1_fails = 0, f3_fails = 0, found3 = 0;
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            for (auto [u, v] : edges) {
                if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            }
            array<uint32_t, 3> A;
            if (!find_3acyc(D, A)) continue;
            found3++;
            double v1 = eval_qks(D, family_6perm(D, A));
            double v3 = eval_qks(D, family_1shift_6perm(D, A));
            min_f1 = min(min_f1, v1);
            min_f3 = min(min_f3, v3);
            if (v1 < 0.5 - 1e-7) f1_fails++;
            if (v3 < 0.5 - 1e-7) f3_fails++;
        }
        cout << name << " (n=" << n << "): chi_vec<=3 in " << found3 << "/" << trials
             << " | F1 min=" << min_f1 << " (fails=" << f1_fails << ")"
             << " | F3 min=" << min_f3 << " (fails=" << f3_fails << ")\n";
    };

    test_named("Grotzsch(chi=4)", 11, grotzsch_edges(), 50);
    test_named("Clebsch(chi=4)", 16, clebsch_edges(), 50);
    test_named("KG(7,2)(chi=5)", 21, kg72_edges(), 30);
    test_named("M(Grotzsch)(chi=5)", 23, mycielski_edges(11, grotzsch_edges()), 30);

    // 3. Test F_all_3part (union of 6-perm over ALL 3-acyclic partitions) on n=7,8 random 3-acyclic digraphs!
    cout << "\n=== Testing F3 (1-shift) failure search on oriented chi_vec<=3 digraphs ===\n";
    for (int n : {7, 8, 9, 10}) {
        double min_f3 = 1.0;
        int fails_f3 = 0;
        for (int trial = 0; trial < 1000; ++trial) {
            Digraph D(n);
            array<uint32_t, 3> A = {0, 0, 0};
            vector<int> part(n);
            for (int v = 0; v < n; ++v) { part[v] = v % 3; A[v % 3] |= (1u << v); }
            double p_in = uniform_real_distribution<double>(0.5, 1.0)(rng);
            double p_cross = uniform_real_distribution<double>(0.6, 1.0)(rng);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (part[u] == part[v]) {
                        if (uniform_real_distribution<double>(0, 1)(rng) < p_in) D.add_arc(u, v);
                    } else if (uniform_real_distribution<double>(0, 1)(rng) < p_cross) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
                }
            }
            double v3 = eval_qks(D, family_1shift_6perm(D, A));
            if (v3 < min_f3) min_f3 = v3;
            if (v3 < 0.5 - 1e-7) fails_f3++;
        }
        cout << "Oriented n=" << n << " (1000 trials): F3(1-shift) min=" << min_f3 << " fails=" << fails_f3 << "\n";
    }
    return 0;
}
