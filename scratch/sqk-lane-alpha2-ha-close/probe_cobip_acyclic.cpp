#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(20261204777ULL);

struct Digraph {
    int n;
    uint32_t out[32], in[32], nonadj[32];
    void init(int n_) { n = n_; for (int i = 0; i < n; ++i) out[i] = in[i] = nonadj[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void finalize() {
        uint32_t all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) nonadj[i] = all & ~(out[i] | in[i] | (1u << i));
    }
};

struct LPRes { double val; vector<double> w; vector<double> p; };

// Solve min_{w in Delta(n)} max_r (A w)_r AND return dual p in Delta(R)
// By solving dual directly via simplex: max sum y_c s.t. A y <= 1, y >= 0 -> shadow prices of constraints are p!
LPRes solve_game(const vector<vector<double>>& A, int n) {
    int R = (int)A.size();
    if (R == 0) return {0.0, vector<double>(n, 1.0/n), {}};
    for (int c = 0; c < n; ++c) {
        double mx = 0;
        for (int r = 0; r < R; ++r) mx = max(mx, A[r][c]);
        if (mx <= 1e-12) { vector<double> w(n, 0.0); w[c] = 1.0; return {0.0, w, vector<double>(R, 1.0/R)}; }
    }
    int m = R, cols = n;
    vector<vector<double>> T(m + 1, vector<double>(cols + 1, 0.0));
    vector<int> B(m), N(cols);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < cols; ++j) T[i][j] = A[i][j];
        T[i][cols] = 1.0; B[i] = cols + i;
    }
    for (int j = 0; j < cols; ++j) { T[m][j] = -1.0; N[j] = j; }
    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r][c];
        for (int i = 0; i <= m; ++i) {
            if (i == r) continue;
            double factor = T[i][c] * inv;
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= cols; ++j) if (j != c) T[i][j] -= factor * T[r][j];
            T[i][c] = -factor;
        }
        for (int j = 0; j <= cols; ++j) if (j != c) T[r][j] *= inv;
        T[r][c] = inv;
        swap(B[r], N[c]);
    };
    for (int iter = 0; iter < 5000; ++iter) {
        int c = -1; double best = -1e-11;
        for (int j = 0; j < cols; ++j) if (T[m][j] < best) { best = T[m][j]; c = j; }
        if (c == -1) break;
        int r = -1; double min_ratio = 1e100;
        for (int i = 0; i < m; ++i) {
            if (T[i][c] > 1e-11) {
                double ratio = T[i][cols] / T[i][c];
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && (r == -1 || B[i] < B[r]))) {
                    min_ratio = ratio; r = i;
                }
            }
        }
        if (r == -1) break;
        pivot(r, c);
    }
    vector<double> y(n, 0.0);
    for (int i = 0; i < m; ++i) if (B[i] < n) y[B[i]] = max(0.0, T[i][cols]);
    double sumy = 0; for (double v : y) sumy += v;
    vector<double> w(n, 0.0);
    if (sumy > 1e-12) for (int i = 0; i < n; ++i) w[i] = y[i] / sumy;
    else w[0] = 1.0;

    // Dual vars: shadow prices for slack variables cols..cols+m-1
    vector<double> p(R, 0.0);
    double sump = 0;
    for (int j = 0; j < cols; ++j) {
        if (N[j] >= cols) {
            p[N[j] - cols] = max(0.0, T[m][j]);
            sump += p[N[j] - cols];
        }
    }
    if (sump > 1e-12) for (double& x : p) x /= sump;

    double exact_val = 0;
    for (int r = 0; r < R; ++r) {
        double s = 0; for (int c = 0; c < n; ++c) s += A[r][c] * w[c];
        exact_val = max(exact_val, s);
    }
    return {exact_val, w, p};
}

// B-cover reduce while keeping track of K1/K2 membership
pair<Digraph, uint32_t> reduce_bcov(Digraph D, uint32_t K2_mask) {
    while (true) {
        int n = D.n;
        uint32_t all = (1u << n) - 1;
        int del = -1;
        for (int u = 0; u < n; ++u) {
            uint32_t np = D.out[u] | (1u << u), npp = np, x = D.out[u];
            while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= D.out[v]; }
            uint32_t Bu = all & ~npp, bm = Bu;
            while (bm) {
                int b = __builtin_ctz(bm); bm &= bm - 1;
                if ((D.in[b] & D.nonadj[u]) == 0) { del = u; break; }
            }
            if (del != -1) break;
        }
        if (del == -1) break;
        Digraph D2; D2.init(n - 1);
        uint32_t nK2 = 0;
        for (int u = 0; u < n; ++u) if (u != del) {
            int nu = (u < del ? u : u - 1);
            if (K2_mask & (1u << u)) nK2 |= (1u << nu);
            for (int v = 0; v < n; ++v) if (v != del && (D.out[u] & (1u << v))) {
                int nv = (v < del ? v : v - 1);
                D2.add_arc(nu, nv);
            }
        }
        D2.finalize();
        D = D2; K2_mask = nK2;
    }
    return {D, K2_mask};
}

int main() {
    for (int mode : {0, 1}) { // 0: |K2|=2 (arbitrary digons), 1: D[K2] transitive tournament (arbitrary size)
        long long tested = 0, fail_U_bipart = 0, fail_U_LP = 0, fail_full_supp = 0;
        double min_U_bipart = 1.0, min_U_LP = 1.0;

        for (int trial = 0; trial < 25000; ++trial) {
            int n = 7 + (trial % 7); // 7..13
            int k2 = (mode == 0 ? 2 : (2 + (trial % (n - 4))));
            int k1 = n - k2;
            Digraph D; D.init(n);
            bool digon = (trial % 3 == 0);
            for (int i = 0; i < k1; ++i) for (int j = i + 1; j < k1; ++j) {
                if (digon && (rng() % 8 == 0)) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
            for (int i = k1; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                if (mode == 1) D.add_arc(i, j); // transitive tournament
                else {
                    if (digon && (rng() % 5 == 0)) { D.add_arc(i, j); D.add_arc(j, i); }
                    else D.add_arc(i, j);
                }
            }
            for (int i = 0; i < k1; ++i) for (int j = k1; j < n; ++j) {
                if (rng() % 3 == 0) continue;
                if (digon && (rng() % 8 == 0)) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
            D.finalize();
            uint32_t K2_init = ((1u << n) - 1) ^ ((1u << k1) - 1);
            auto [Dr, K2] = reduce_bcov(D, K2_init);
            int m = Dr.n;
            if (m <= 1) continue;
            uint32_t all = (1u << m) - 1;
            uint32_t K1 = all & ~K2;
            if (K1 == 0 || K2 == 0) continue;

            // Find global kings in K2
            uint32_t Kglob = 0;
            for (int u = 0; u < m; ++u) {
                if (!(K2 & (1u << u))) continue;
                uint32_t np = Dr.out[u] | (1u << u), npp = np, x = Dr.out[u];
                while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= Dr.out[v]; }
                if (npp == all) Kglob |= (1u << u);
            }
            uint32_t U = K1 | Kglob;
            tested++;

            // 1. Test V x U LP (does there exist p in Delta(U) covering ALL of V at >= 1/2?)
            vector<int> Uv;
            for (int u = 0; u < m; ++u) if (U & (1u << u)) Uv.push_back(u);
            vector<vector<double>> AU;
            for (int u : Uv) {
                vector<double> row(m, 0.0);
                uint32_t np = Dr.out[u] | (1u << u);
                for (int v = 0; v < m; ++v) {
                    if (np & (1u << v)) row[v] = 1.0;
                    else if (Dr.nonadj[u] & (1u << v)) row[v] = 0.5;
                }
                AU.push_back(move(row));
            }
            auto resLP = solve_game(AU, m);
            min_U_LP = min(min_U_LP, resLP.val);
            if (resLP.val < 0.5 - 1e-6) fail_U_LP++;

            // 2. Test bipartisan p_U* on D[U] (does it cover K2 \ Kglob at >= 1/2?)
            int ku = Uv.size();
            vector<vector<double>> BU(ku, vector<double>(ku, 0.0));
            for (int i = 0; i < ku; ++i) {
                int u = Uv[i];
                uint32_t np = Dr.out[u] | (1u << u);
                for (int j = 0; j < ku; ++j) {
                    int v = Uv[j];
                    if (np & (1u << v)) BU[i][j] = 1.0;
                    else if (Dr.nonadj[u] & (1u << v)) BU[i][j] = 0.5;
                }
            }
            auto resB = solve_game(BU, ku);
            double worst_cov = 1.0;
            for (int v = 0; v < m; ++v) {
                double cov = 0;
                for (int i = 0; i < ku; ++i) {
                    int u = Uv[i];
                    if ((Dr.out[u] | (1u << u)) & (1u << v)) cov += resB.p[i];
                    else if (Dr.nonadj[u] & (1u << v)) cov += 0.5 * resB.p[i];
                }
                worst_cov = min(worst_cov, cov);
            }
            min_U_bipart = min(min_U_bipart, worst_cov);
            if (worst_cov < 0.5 - 1e-6) fail_U_bipart++;
        }
        cout << (mode == 0 ? "|K2|=2" : "D[K2] transitive") << " tested=" << tested
             << " | V x U LP: fails=" << fail_U_LP << " min=" << fixed << setprecision(6) << min_U_LP
             << " | p_U* bipartisan: fails=" << fail_U_bipart << " min=" << min_U_bipart << "\n";
    }
    return 0;
}
