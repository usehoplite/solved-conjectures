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
    bool is_alpha2() const {
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) if (!adj(i, j))
                for (int k = j + 1; k < n; ++k) if (!adj(i, k) && !adj(j, k)) return false;
        return true;
    }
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
            for (int j = i + 1; j < n; ++j) if (!adj(i, j)) {
                uint32_t m = (1U << i) | (1U << j);
                if (Npp(m) == all) qks.push_back(m);
            }
        return qks;
    }
};

// For a FIXED graph D and a FIXED non-QK IS I (with B = B(I) != 0 and no 2-QK in D[B]):
// Can we find a weight vector w >= 0, sum w = 1 such that:
//   w(N^+[I]) >= w(N^+[J]) for all IS J (so I is a max-cov IS!)
//   AND w(N^+[Q]) < 1/2 for all Q in Q_sub (where Q_sub = QKs intersecting B, or QKs containing a king of D[B])?!
// That's an EXACT LP!!
// Maximize t = 1/2 - max_{Q in Q_sub} w(N^+[Q])? Even simpler:
// Minimize v s.t. sum w = 1, w >= 0,
//   w(N^+[I]) >= w(N^+[J]) for all IS J,
//   w(N^+[Q]) <= v for all Q in Q_sub!
// If min v < 1/2, we have an EXACT COUNTEREXAMPLE (D, w) to H1 / H2!!
// Notice: we don't even have to guess w! LP finds the WORST-CASE w for EVERY non-QK I!

double min_h2_for_I(const Digraph& D, const vector<uint32_t>& qks, uint32_t I, bool require_king_B, vector<double>& out_w) {
    int n = D.n;
    uint32_t all = (1U << n) - 1;
    uint32_t B = all & ~D.Npp(I);
    if (B == 0) return 1.0;
    // Check if D[B] has any 2-QK
    for (uint32_t Q : qks) if (__builtin_popcount(Q) == 2 && (Q & ~B) == 0) return 1.0;
    uint32_t kings_B = 0;
    for (int b = 0; b < n; ++b) if ((B >> b) & 1U) {
        uint32_t r1 = (1U << b) | (D.out[b] & B);
        uint32_t r2 = r1, t = r1;
        while (t) { int a = __builtin_ctz(t); t &= t - 1; r2 |= (D.out[a] & B); }
        if ((r2 & B) == B) kings_B |= (1U << b);
    }
    uint32_t target_mask = require_king_B ? kings_B : B;
    vector<uint32_t> qsub;
    for (uint32_t Q : qks) if (Q & target_mask) qsub.push_back(Q);
    if (qsub.empty()) return 0.0; // instant counterexample if I can be max-cov!

    // Collect all IS J
    vector<uint32_t> all_is;
    for (int i = 0; i < n; ++i) {
        all_is.push_back(1U << i);
        for (int j = i + 1; j < n; ++j) if (!D.adj(i, j)) all_is.push_back((1U << i) | (1U << j));
    }

    // Variables: w_0..w_{n-1}, v (n+1 vars). Maximize -v!
    // Constraints:
    //   sum w_i <= 1, -sum w_i <= -1
    //   w(N^+[J]) - w(N^+[I]) <= 0   for all J in all_is
    //   w(N^+[Q]) - v <= 0           for all Q in qsub
    uint32_t covI = D.Np(I);
    int rows = 2 + (int)all_is.size() + (int)qsub.size();
    vector<vector<double>> A(rows, vector<double>(n + 1, 0.0));
    vector<double> b(rows, 0.0), c(n + 1, 0.0);
    c[n] = -1.0;
    for (int i = 0; i < n; ++i) { A[0][i] = 1.0; A[1][i] = -1.0; }
    b[0] = 1.0; b[1] = -1.0;
    int r = 2;
    for (uint32_t J : all_is) {
        uint32_t covJ = D.Np(J);
        for (int i = 0; i < n; ++i) {
            double d = (((covJ >> i) & 1U) ? 1.0 : 0.0) - (((covI >> i) & 1U) ? 1.0 : 0.0);
            A[r][i] = d;
        }
        r++;
    }
    for (uint32_t Q : qsub) {
        uint32_t covQ = D.Np(Q);
        for (int i = 0; i < n; ++i) if ((covQ >> i) & 1U) A[r][i] = 1.0;
        A[r][n] = -1.0;
        r++;
    }
    auto [opt, x, y] = Simplex::solve(A, b, c);
    if (x.empty() || opt < -1e8) return 1.0; // infeasible (I cannot be max-cov IS!)
    out_w.assign(x.begin(), x.begin() + n);
    return -opt;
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
    mt19937_64 rng(2026);
    double min_h1 = 1.0, min_h2 = 1.0;
    int h1_ce = 0, h2_ce = 0, checked_I = 0;
    for (int trial = 0; trial < 400; ++trial) {
        int n = 6 + (trial % 4); // 6..9
        Digraph D = rand_alpha2(n, (trial % 2 == 0), ((trial / 2) % 2 == 0), rng);
        auto qks = D.all_qks();
        vector<uint32_t> all_is;
        for (int i = 0; i < n; ++i) {
            all_is.push_back(1U << i);
            for (int j = i + 1; j < n; ++j) if (!D.adj(i, j)) all_is.push_back((1U << i) | (1U << j));
        }
        for (uint32_t I : all_is) {
            uint32_t all = (1U << n) - 1;
            if (D.Npp(I) == all) continue;
            checked_I++;
            vector<double> w;
            double v2 = min_h2_for_I(D, qks, I, true, w);
            if (v2 < min_h2) min_h2 = v2;
            if (v2 < 0.5 - 1e-6) {
                h2_ce++;
                double v1 = min_h2_for_I(D, qks, I, false, w);
                if (v1 < min_h1) min_h1 = v1;
                if (v1 < 0.5 - 1e-6) h1_ce++;
            }
        }
    }
    cout << "Exact-LP worst-case w test over 400 alpha<=2 graphs (n=6..9, " << checked_I << " non-QK IS):" << endl;
    cout << "  H2 (king of D[B(I*)] QK >= 1/2): min=" << min_h2 << " CEs=" << h2_ce << endl;
    cout << "  H1 (any QK intersecting B(I*) >= 1/2): min=" << min_h1 << " CEs=" << h1_ce << endl;
    return 0;
}
