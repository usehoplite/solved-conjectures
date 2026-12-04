#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(202612041111ULL);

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

vector<double> solve_game_p(const vector<vector<double>>& A, int n) {
    int R = (int)A.size();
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
    vector<double> p(R, 0.0);
    double sump = 0;
    for (int j = 0; j < cols; ++j) {
        if (N[j] >= cols) { p[N[j] - cols] = max(0.0, T[m][j]); sump += p[N[j] - cols]; }
    }
    if (sump > 1e-12) for (double& x : p) x /= sump;
    return p;
}

int main() {
    long long tested = 0, qk_fails = 0, sym_fails = 0, dom_fails = 0, cov_fails = 0;
    double min_cov = 1.0;

    for (int trial = 0; trial < 50000; ++trial) {
        int n = 4 + (trial % 10); // 4..13
        int k2 = 1 + (trial % (n - 1));
        int k1 = n - k2;
        Digraph D; D.init(n);
        double p_dig = (trial % 3 == 0) ? 0.25 : 0.0;
        double p_non = 0.2 + 0.6 * ((trial / 3) % 4) / 3.0;

        // K1 = 0..k1-1 (semicomplete, arbitrary digons)
        for (int i = 0; i < k1; ++i) for (int j = i + 1; j < k1; ++j) {
            if (uniform_real_distribution<double>(0, 1)(rng) < p_dig) { D.add_arc(i, j); D.add_arc(j, i); }
            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
        }
        // K2 = k1..n-1 (dominating order: i -> j for all k1 <= i < j < n; optional reverse digons!)
        for (int i = k1; i < n; ++i) for (int j = i + 1; j < n; ++j) {
            D.add_arc(i, j);
            if (uniform_real_distribution<double>(0, 1)(rng) < p_dig) D.add_arc(j, i);
        }
        // Between K1 and K2: arbitrary arcs, digons, non-edges
        for (int i = 0; i < k1; ++i) for (int j = k1; j < n; ++j) {
            if (uniform_real_distribution<double>(0, 1)(rng) < p_non) continue;
            if (uniform_real_distribution<double>(0, 1)(rng) < p_dig) { D.add_arc(i, j); D.add_arc(j, i); }
            else if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
        }
        D.finalize();

        // Exhaustive B-covered deletion (keeping K2 order!)
        vector<int> is_k2(n, 0);
        for (int i = k1; i < n; ++i) is_k2[i] = 1;

        while (true) {
            int m = D.n;
            uint32_t all = (1u << m) - 1;
            int del = -1;
            for (int u = 0; u < m; ++u) {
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
            Digraph D2; D2.init(m - 1);
            vector<int> nk2;
            for (int u = 0; u < m; ++u) if (u != del) nk2.push_back(is_k2[u]);
            for (int u = 0; u < m; ++u) if (u != del) {
                int nu = (u < del ? u : u - 1);
                for (int v = 0; v < m; ++v) if (v != del && (D.out[u] & (1u << v))) {
                    D2.add_arc(nu, (v < del ? v : v - 1));
                }
            }
            D2.finalize();
            D = D2; is_k2 = nk2;
        }

        int m = D.n;
        if (m <= 1) continue;
        tested++;
        uint32_t all = (1u << m) - 1;
        uint32_t B[32];
        for (int u = 0; u < m; ++u) {
            uint32_t np = D.out[u] | (1u << u), npp = np, x = D.out[u];
            while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= D.out[v]; }
            B[u] = all & ~npp;
        }

        // Build U = K1 u Kglob and Q_u for each u in U
        vector<int> U;
        vector<uint32_t> Q_cov;
        for (int u = 0; u < m; ++u) {
            if (!is_k2[u]) {
                U.push_back(u);
                if (D.nonadj[u] == 0) {
                    if (B[u] != 0) qk_fails++;
                    Q_cov.push_back(D.out[u] | (1u << u));
                } else {
                    // Smallest index in M(u) (since K2 vertices retain their relative order!)
                    int z = __builtin_ctz(D.nonadj[u]);
                    if ((B[u] & B[z]) != 0) qk_fails++;
                    Q_cov.push_back(D.out[u] | (1u << u) | D.out[z] | (1u << z));
                }
            } else if (B[u] == 0) {
                U.push_back(u);
                Q_cov.push_back(D.out[u] | (1u << u));
            }
        }
        int ku = U.size();
        // Verify C[i, j] + C[j, i] >= 1 on U x U
        for (int i = 0; i < ku; ++i)
            for (int j = 0; j < ku; ++j)
                if (!((Q_cov[i] & (1u << U[j])) || (Q_cov[j] & (1u << U[i])))) sym_fails++;

        // Verify every v not in U is dominated by some b* in U
        for (int v = 0; v < m; ++v) {
            bool inU = false;
            for (int u : U) if (u == v) inU = true;
            if (inU) continue;
            bool found_dom = false;
            for (int b : U) {
                bool dom = true;
                for (int i = 0; i < ku; ++i) {
                    if ((Q_cov[i] & (1u << b)) && !(Q_cov[i] & (1u << v))) { dom = false; break; }
                }
                if (dom) { found_dom = true; break; }
            }
            if (!found_dom) dom_fails++;
        }

        // Solve U x U game and verify coverage of ALL v in V
        vector<vector<double>> C(ku, vector<double>(ku, 0.0));
        for (int i = 0; i < ku; ++i)
            for (int j = 0; j < ku; ++j)
                if (Q_cov[i] & (1u << U[j])) C[i][j] = 1.0;
        auto p = solve_game_p(C, ku);
        for (int v = 0; v < m; ++v) {
            double cov = 0;
            for (int i = 0; i < ku; ++i) if (Q_cov[i] & (1u << v)) cov += p[i];
            min_cov = min(min_cov, cov);
            if (cov < 0.5 - 1e-6) cov_fails++;
        }
    }
    cout << "tested=" << tested << " qk_fails=" << qk_fails << " sym_fails=" << sym_fails
         << " dom_fails=" << dom_fails << " cov_fails=" << cov_fails
         << " min_cov=" << fixed << setprecision(6) << min_cov << "\n";
    return 0;
}
