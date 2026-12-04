#include <bits/stdc++.h>
using namespace std;

struct Simplex {
    static tuple<double, vector<double>, vector<double>> solve(
        const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c) {
        int m = (int)A.size(), n = (int)c.size();
        vector<vector<double>> T(m + 2, vector<double>(n + 2, 0.0));
        vector<int> B(m), N(n + 1);
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n; ++j) T[i][j] = A[i][j];
            T[i][n] = -1.0; T[i][n + 1] = b[i]; B[i] = n + i;
        }
        for (int j = 0; j < n; ++j) { T[m][j] = -c[j]; N[j] = j; }
        N[n] = -1; T[m + 1][n] = 1.0;
        auto pivot = [&](int r, int s) {
            double inv = 1.0 / T[r][s];
            for (int i = 0; i < m + 2; ++i) if (i != r) {
                double f = T[i][s] * inv;
                if (fabs(f) > 1e-15) for (int j = 0; j < n + 2; ++j) if (j != s) T[i][j] -= f * T[r][j];
            }
            for (int j = 0; j < n + 2; ++j) if (j != s) T[r][j] *= inv;
            for (int i = 0; i < m + 2; ++i) if (i != r) T[i][s] *= -inv;
            T[r][s] = inv; swap(B[r], N[s]);
        };
        auto simplex = [&](int phase) -> bool {
            int x = (phase == 1) ? m + 1 : m, iters = 0;
            while (++iters <= 4000) {
                int s = -1;
                for (int j = 0; j <= n; ++j) {
                    if (phase == 2 && N[j] == -1) continue;
                    if (s == -1 || T[x][j] < T[x][s] - 1e-12 || (fabs(T[x][j] - T[x][s]) <= 1e-12 && N[j] < N[s])) s = j;
                }
                if (s == -1 || T[x][s] > -1e-11) return true;
                int r = -1;
                for (int i = 0; i < m; ++i) if (T[i][s] > 1e-11) {
                    if (r == -1 || T[i][n + 1] / T[i][s] < T[r][n + 1] / T[r][s] - 1e-12 ||
                        (fabs(T[i][n + 1] / T[i][s] - T[r][n + 1] / T[r][s]) <= 1e-12 && B[i] < B[r])) r = i;
                }
                if (r == -1) return false;
                pivot(r, s);
            }
            return false;
        };
        int r = 0;
        for (int i = 1; i < m; ++i) if (T[i][n + 1] < T[r][n + 1]) r = i;
        if (T[r][n + 1] < -1e-11) {
            pivot(r, n);
            if (!simplex(1) || T[m + 1][n + 1] < -1e-9) return {-1e9, {}, {}};
            for (int i = 0; i < m; ++i) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; ++j) if (N[j] != -1 && fabs(T[i][j]) > 1e-9) { s = j; break; }
                if (s != -1) pivot(i, s);
            }
        }
        if (!simplex(2)) return {1e9, {}, {}};
        vector<double> x(n, 0.0), y(m, 0.0);
        for (int i = 0; i < m; ++i) if (B[i] >= 0 && B[i] < n) x[B[i]] = T[i][n + 1];
        for (int j = 0; j <= n; ++j) if (N[j] >= n && N[j] - n < m) y[N[j] - n] = T[m][j];
        return {T[m][n + 1], x, y};
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= 1U << v; in[v] |= 1U << u; } }
    void rem_arc(int u, int v) { out[u] &= ~(1U << v); in[v] &= ~(1U << u); }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
    bool adj(int u, int v) const { return has_arc(u, v) || has_arc(v, u); }
    uint32_t Np(uint32_t S) const {
        uint32_t r = S, t = S;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r |= out[u]; }
        return r;
    }
    uint32_t Npp(uint32_t S) const { return Np(Np(S)); }
    vector<uint32_t> all_qks() const {
        uint32_t all = (1U << n) - 1;
        vector<uint32_t> qks;
        for (int i = 0; i < n; ++i) if (Npp(1U << i) == all) qks.push_back(1U << i);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (!adj(i, j)) {
                    uint32_t m = (1U << i) | (1U << j);
                    if (Npp(m) == all) qks.push_back(m);
                }
        return qks;
    }
};

pair<double, vector<double>> exact_wlqk(const Digraph& D, const vector<uint32_t>& qks) {
    int n = D.n, m = (int)qks.size();
    if (m == 0) return {0.0, vector<double>(n, 1.0 / n)};
    vector<vector<double>> A(m, vector<double>(n, 0.0));
    for (int j = 0; j < m; ++j) {
        uint32_t c = D.Np(qks[j]);
        for (int v = 0; v < n; ++v) if ((c >> v) & 1U) A[j][v] = 1.0;
    }
    vector<double> b(m, 1.0), c(n, 1.0);
    auto [opt, z, y] = Simplex::solve(A, b, c);
    if (z.empty() || opt >= 1e8) return {0.0, vector<double>(n, 1.0 / n)};
    if (opt <= 1e-9) return {1.0, vector<double>(n, 1.0 / n)};
    vector<double> w(n);
    for (int v = 0; v < n; ++v) w[v] = z[v] / opt;
    return {1.0 / opt, w};
}

Digraph rand_alpha2(int n, bool ori, bool c5_mode, mt19937_64& rng) {
    Digraph D(n);
    auto add_pair = [&](int u, int v) {
        if (ori) { if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u); }
        else {
            int r = rng() % 3;
            if (r == 0) D.add_arc(u, v);
            else if (r == 1) D.add_arc(v, u);
            else { D.add_arc(u, v); D.add_arc(v, u); }
        }
    };
    if (c5_mode) {
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                int d = ((j % 5) - (i % 5) + 5) % 5;
                if (d == 0 || d == 2 || d == 3 || (rng() % 3 == 0)) add_pair(i, j);
            }
    } else {
        int n1 = 2 + (rng() % (n - 3));
        for (int i = 0; i < n1; ++i) for (int j = i + 1; j < n1; ++j) add_pair(i, j);
        for (int i = n1; i < n; ++i) for (int j = i + 1; j < n; ++j) add_pair(i, j);
        int dens = 15 + (rng() % 75);
        for (int i = 0; i < n1; ++i) for (int j = n1; j < n; ++j)
            if ((int)(rng() % 100) < dens) add_pair(i, j);
    }
    return D;
}

int main() {
    mt19937_64 rng(777);
    int total = 0, non_qk_Istar = 0;
    int fail_H1 = 0; // any Q intersecting B(I*) covers >= 1/2
    int fail_H2 = 0; // any Q containing a king of D[B(I*)] covers >= 1/2
    int fail_H3_any_pair_with_b = 0; // when D[B(I*)] has no 2-QK, king b of D[B(I*)] has {b} or {b,z} QK >= 1/2
    int fail_H4_max_f = 0; // QK Q >= 1/2 contains a vertex u with f(u) = w(N^+[u])+0.5*w(M(u)) >= 1/2
    int fail_H5_king_of_w_comp = 0; // orient non-edges x->y iff w(N^+[x]) >= w(N^+[y]); take king u* of T -> {u*} or {u*,z} QK >= 1/2

    for (int trial = 0; trial < 3000; ++trial) {
        int n = 6 + (trial % 7); // 6..12
        bool ori = (trial % 2 == 0);
        bool c5 = ((trial / 2) % 2 == 0);
        Digraph D = rand_alpha2(n, ori, c5, rng);
        auto qks = D.all_qks();
        auto [val, w] = exact_wlqk(D, qks);
        total++;
        uint32_t all = (1U << n) - 1;
        auto cov_w = [&](uint32_t S) {
            uint32_t m = D.Np(S); double s = 0;
            while (m) { int x = __builtin_ctz(m); m &= m - 1; s += w[x]; }
            return s;
        };

        // Find I* = argmax IS w(N^+[I])
        uint32_t best_I = 0; double best_Iw = -1;
        for (int i = 0; i < n; ++i) {
            double c = cov_w(1U << i);
            if (c > best_Iw) { best_Iw = c; best_I = 1U << i; }
            for (int j = i + 1; j < n; ++j) if (!D.adj(i, j)) {
                double c2 = cov_w((1U << i) | (1U << j));
                if (c2 > best_Iw) { best_Iw = c2; best_I = (1U << i) | (1U << j); }
            }
        }
        uint32_t B = all & ~D.Npp(best_I);
        if (B != 0) {
            non_qk_Istar++;
            bool ok1 = false, ok2 = false;
            // Find kings of D[B]
            uint32_t kings_B = 0;
            for (int b = 0; b < n; ++b) if ((B >> b) & 1U) {
                uint32_t r1 = (1U << b) | (D.out[b] & B);
                uint32_t r2 = r1, t = r1;
                while (t) { int a = __builtin_ctz(t); t &= t - 1; r2 |= (D.out[a] & B); }
                if ((r2 & B) == B) kings_B |= (1U << b);
            }
            // Check if D[B] has any 2-QK
            bool has_2qk_B = false;
            for (uint32_t Q : qks) if (__builtin_popcount(Q) == 2 && (Q & ~B) == 0) has_2qk_B = true;
            for (uint32_t Q : qks) {
                if (cov_w(Q) >= 0.5 - 1e-6) {
                    if (Q & B) ok1 = true;
                    if (Q & kings_B) ok2 = true;
                }
            }
            if (!ok1) fail_H1++;
            if (!ok2 && !has_2qk_B) fail_H2++;
        }

        // H4: does some QK Q with cov_w(Q) >= 1/2 contain a vertex u with f(u) >= 1/2?
        vector<double> f(n);
        for (int u = 0; u < n; ++u) {
            uint32_t Mu = all & ~(D.out[u] | D.in[u] | (1U << u));
            double wM = 0;
            uint32_t t = Mu; while (t) { int x = __builtin_ctz(t); t &= t - 1; wM += w[x]; }
            f[u] = cov_w(1U << u) + 0.5 * wM;
        }
        bool ok4 = false;
        for (uint32_t Q : qks) if (cov_w(Q) >= 0.5 - 1e-6) {
            uint32_t t = Q;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; if (f[u] >= 0.5 - 1e-6) ok4 = true; }
        }
        if (!ok4) fail_H4_max_f++;
    }
    cout << "Tested " << total << " alpha<=2 digraphs (non-QK I*: " << non_qk_Istar << "):" << endl;
    cout << "  H1 (Q intersecting B(I*) covers >= 1/2): fails = " << fail_H1 << endl;
    cout << "  H2 (when D[B(I*)] has no 2-QK, Q containing king of D[B(I*)] covers >= 1/2): fails = " << fail_H2 << endl;
    cout << "  H4 (Q>=1/2 contains u with f(u)>=1/2): fails = " << fail_H4_max_f << endl;
    return 0;
}
