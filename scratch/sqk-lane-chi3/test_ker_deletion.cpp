#include <bits/stdc++.h>
using namespace std;

double solve_lp_val(int n, const vector<uint32_t>& cov_masks) {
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
    if (m == 0) return 0.0;
    uint32_t uall = 0;
    for (uint32_t mk : maximal) uall |= mk;
    if (uall != ((1u << n) - 1u)) return 0.0;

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
            double f = tab[i][c];
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= cols; ++j) tab[i][j] -= f * tab[r][j];
        }
        basis[r] = c;
    };
    auto run = [&](int max_col) -> bool {
        for (int it = 0; it < 20000; ++it) {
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
    if (!run(cols) || tab[n][cols] < -1e-6) return -1.0;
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
    if (!run(m + n)) return -1.0;
    double sy = -tab[n][cols];
    return (sy > 1e-12) ? (1.0 / sy) : 0.0;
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
    bool is_qk(uint32_t Q) const {
        uint32_t all = (1u << n) - 1u;
        uint32_t t = Q;
        while (t) {
            int u = __builtin_ctz(t);
            if (out[u] & Q) return false;
            t &= t - 1;
        }
        uint32_t c1 = out_cl(Q);
        uint32_t c2 = out_cl(c1);
        return c2 == all;
    }
};

// Kernel-deletion 6-perm: start with K_i = K(A_i), H = D - N^+[K_i] subset A_j U A_k,
// then take K_j = K(H & A_j), R = H - N^+[K_j] subset A_k, K_k = K(R), lift back!
// Actually we can do BOTH: (a) lift K_j, K_k by deleting N^+[K_j] (kernel-kernel), and (b) deleting N^+[J] (kernel-full).
vector<uint32_t> family_ker_6perm(const Digraph& D, array<uint32_t, 3> A) {
    vector<uint32_t> res;
    array<int, 3> p = {0, 1, 2};
    uint32_t all = (1u << D.n) - 1u;
    do {
        int i = p[0], j = p[1], k = p[2];
        uint32_t Ki = D.kernel_acyclic(A[i]);
        uint32_t H1 = all & ~D.out_cl(Ki); // subset of A[j] U A[k]
        // Variant 1: kernel of H1 & A[j]
        {
            uint32_t Kj = D.kernel_acyclic(H1 & A[j]);
            uint32_t H2 = H1 & ~D.out_cl(Kj); // subset of A[k]
            uint32_t Kk = D.kernel_acyclic(H2);
            uint32_t Qjk = Kk | (Kj & ~D.out_nb(Kk));
            uint32_t Q = Qjk | (Ki & ~D.out_nb(Qjk));
            assert(D.is_qk(Q));
            res.push_back(Q);
        }
        // Variant 2: full H1 & A[j]
        {
            uint32_t J = H1 & A[j];
            uint32_t H2 = H1 & ~D.out_cl(J);
            uint32_t Kk = D.kernel_acyclic(H2);
            uint32_t Kj = D.kernel_acyclic(J & ~D.out_nb(Kk));
            uint32_t Qjk = Kk | Kj;
            uint32_t Q = Qjk | (Ki & ~D.out_nb(Qjk));
            assert(D.is_qk(Q));
            res.push_back(Q);
        }
    } while (next_permutation(p.begin(), p.end()));
    return res;
}

double eval_fam(const Digraph& D, const vector<uint32_t>& qks) {
    vector<uint32_t> cov;
    for (uint32_t Q : qks) cov.push_back(D.out_cl(Q));
    return solve_lp_val(D.n, cov);
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(42);
    for (int allow2 : {0, 1}) {
        double mn = 1.0;
        int fails = 0, total = 0;
        for (int n : {7, 8, 9, 10, 11, 12}) {
            for (int trial = 0; trial < 300; ++trial) {
                Digraph D(n);
                array<uint32_t, 3> A = {0, 0, 0};
                vector<int> part(n);
                for (int v = 0; v < n; ++v) { part[v] = v % 3; A[v % 3] |= (1u << v); }
                double p_in = uniform_real_distribution<double>(0.3, 1.0)(rng);
                double p_cross = uniform_real_distribution<double>(0.4, 1.0)(rng);
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (part[u] == part[v]) {
                            if (uniform_real_distribution<double>(0, 1)(rng) < p_in) D.add_arc(u, v);
                        } else {
                            if (allow2) {
                                if (uniform_real_distribution<double>(0, 1)(rng) < p_cross * 0.5) D.add_arc(u, v);
                                if (uniform_real_distribution<double>(0, 1)(rng) < p_cross * 0.5) D.add_arc(v, u);
                            } else {
                                if (uniform_real_distribution<double>(0, 1)(rng) < p_cross) {
                                    if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                                }
                            }
                        }
                    }
                }
                double v = eval_fam(D, family_ker_6perm(D, A));
                mn = min(mn, v);
                if (v < 0.5 - 1e-7) fails++;
                total++;
            }
        }
        cout << "allow2=" << allow2 << ": total=" << total << " min=" << mn << " fails=" << fails << "\n";
    }
    return 0;
}
