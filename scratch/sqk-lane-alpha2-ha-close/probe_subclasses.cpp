#include <bits/stdc++.h>
using namespace std;

static mt19937_64 rng(20261204333ULL);

struct Digraph {
    int n;
    uint32_t out[32], in[32], nonadj[32];
    void init(int n_) { n = n_; for (int i = 0; i < n; ++i) out[i] = in[i] = nonadj[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    void finalize() {
        uint32_t all = (1u << n) - 1;
        for (int i = 0; i < n; ++i) nonadj[i] = all & ~(out[i] | in[i] | (1u << i));
    }
    bool alpha_le_2() const {
        for (int u = 0; u < n; ++u) {
            uint32_t m = nonadj[u];
            while (m) { int v = __builtin_ctz(m); m &= m - 1; if (v > u && (nonadj[u] & nonadj[v])) return false; }
        }
        return true;
    }
    int max_nondeg() const {
        int d = 0;
        for (int u = 0; u < n; ++u) d = max(d, __builtin_popcount(nonadj[u]));
        return d;
    }
};

struct LPRes { double val; vector<double> w; };

LPRes solve_minmax(const vector<vector<double>>& A, int n) {
    int R = (int)A.size();
    if (R == 0) { vector<double> w(n, 0.0); w[0] = 1.0; return {0.0, w}; }
    for (int c = 0; c < n; ++c) {
        double mx = 0;
        for (int r = 0; r < R; ++r) mx = max(mx, A[r][c]);
        if (mx <= 1e-12) { vector<double> w(n, 0.0); w[c] = 1.0; return {0.0, w}; }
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
    if (sumy <= 1e-12) return {1.0, vector<double>(n, 1.0 / n)};
    vector<double> w(n);
    for (int i = 0; i < n; ++i) w[i] = y[i] / sumy;
    double exact_val = 0;
    for (int r = 0; r < R; ++r) {
        double s = 0; for (int c = 0; c < n; ++c) s += A[r][c] * w[c];
        exact_val = max(exact_val, s);
    }
    return {exact_val, w};
}

// Exhaustively B-cover reduce D, then compute V x S_ok LP value!
double eval_reduced_Vsok(Digraph D) {
    while (true) {
        int n = D.n;
        uint32_t all = (1u << n) - 1;
        int del = -1;
        for (int u = 0; u < n; ++u) {
            uint32_t np = D.out[u] | (1u << u), npp = np, x = D.out[u];
            while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= D.out[v]; }
            uint32_t Bu = all & ~npp;
            uint32_t bm = Bu;
            while (bm) {
                int b = __builtin_ctz(bm); bm &= bm - 1;
                if ((D.in[b] & D.nonadj[u]) == 0) { del = u; break; }
            }
            if (del != -1) break;
        }
        if (del == -1) break;
        Digraph D2; D2.init(n - 1);
        for (int u = 0; u < n; ++u) if (u != del) {
            int nu = (u < del ? u : u - 1);
            for (int v = 0; v < n; ++v) if (v != del && (D.out[u] & (1u << v))) {
                int nv = (v < del ? v : v - 1);
                D2.add_arc(nu, nv);
            }
        }
        D2.finalize();
        D = D2;
    }
    int n = D.n;
    if (n <= 1) return 1.0;
    uint32_t all = (1u << n) - 1;
    uint32_t B[32], Mqk[32] = {0};
    for (int u = 0; u < n; ++u) {
        uint32_t np = D.out[u] | (1u << u), npp = np, x = D.out[u];
        while (x) { int v = __builtin_ctz(x); x &= x - 1; npp |= D.out[v]; }
        B[u] = all & ~npp;
    }
    for (int u = 0; u < n; ++u) {
        uint32_t m = D.nonadj[u];
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            if (v > u && (B[u] & B[v]) == 0) { Mqk[u] |= (1u << v); Mqk[v] |= (1u << u); }
        }
    }
    // Check S_ok for each u
    vector<vector<double>> A;
    for (int u = 0; u < n; ++u) {
        bool sok = false;
        if (B[u] == 0) sok = true;
        else if (D.nonadj[u] && Mqk[u]) {
            vector<int> mv, qv;
            for (int x = 0; x < n; ++x) {
                if (D.nonadj[u] & (1u << x)) mv.push_back(x);
                if (Mqk[u] & (1u << x)) qv.push_back(x);
            }
            vector<vector<double>> sub;
            for (int v : qv) {
                vector<double> r(mv.size(), 0.0);
                uint32_t np = D.out[v] | (1u << v);
                for (size_t j = 0; j < mv.size(); ++j) if (np & (1u << mv[j])) r[j] = 1.0;
                sub.push_back(move(r));
            }
            sok = (solve_minmax(sub, (int)mv.size()).val >= 0.5 - 1e-7);
        }
        if (sok) {
            vector<double> row(n, 0.0);
            uint32_t np = D.out[u] | (1u << u);
            for (int v = 0; v < n; ++v) {
                if (np & (1u << v)) row[v] = 1.0;
                else if (D.nonadj[u] & (1u << v)) row[v] = 0.5;
            }
            A.push_back(move(row));
        }
    }
    return solve_minmax(A, n).val;
}

// SA for a subclass:
// mode 0: Delta(D_bar) <= 3
// mode 1: co-bipartite with D[K2] acyclic (transitive tournament on K2)
// mode 2: co-bipartite with |K2| <= 2
void test_mode(int mode, const string& name) {
    double global_min = 1.0;
    int fails = 0;
    long long evals = 0;
    for (int n : {8, 10, 12, 13, 14}) {
        double best_n = 1.0;
        for (int r = 0; r < 25; ++r) {
            Digraph D; D.init(n);
            int k2 = (mode == 2 ? 2 : n / 2);
            int k1 = n - k2;
            if (mode == 0) {
                // Start with tournament + random matching/3-regular non-edges
                for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j)
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                D.finalize();
            } else {
                // K1 = 0..k1-1, K2 = k1..n-1
                for (int i = 0; i < k1; ++i) for (int j = i + 1; j < k1; ++j)
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                for (int i = k1; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                    if (mode == 1) D.add_arc(i, j); // acyclic!
                    else { if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i); }
                }
                for (int i = 0; i < k1; ++i) for (int j = k1; j < n; ++j) {
                    if (rng() % 3 == 0) continue;
                    if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                }
                D.finalize();
            }
            double cval = eval_reduced_Vsok(D); evals++;
            best_n = min(best_n, cval); global_min = min(global_min, cval);
            if (cval < 0.5 - 1e-6) fails++;

            double temp = 0.03;
            for (int st = 0; st < 800; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % (n - 1);
                if (v >= u) v++;
                if (mode == 1 && u >= k1 && v >= k1) continue; // keep K2 acyclic!
                bool same_part = (mode >= 1) && ((u < k1) == (v < k1));
                int state = same_part ? (rng() % 2) : (rng() % 3);
                D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                if (state == 0) D2.add_arc(u, v);
                else if (state == 1) D2.add_arc(v, u);
                D2.finalize();
                if (!D2.alpha_le_2()) continue;
                if (mode == 0 && D2.max_nondeg() > 3) continue;
                double val2 = eval_reduced_Vsok(D2); evals++;
                if (val2 < 0.5 - 1e-6) {
                    fails++;
                    best_n = min(best_n, val2); global_min = min(global_min, val2);
                    break;
                }
                if (val2 < cval || uniform_real_distribution<double>(0, 1)(rng) < exp((cval - val2) / temp)) {
                    D = D2; cval = val2;
                    best_n = min(best_n, cval); global_min = min(global_min, cval);
                }
                temp *= 0.996;
            }
            if (fails > 0) break;
        }
        if (fails > 0) break;
    }
    cout << name << ": evals=" << evals << " fails=" << fails << " global_min=" << fixed << setprecision(6) << global_min << "\n";
}

int main() {
    test_mode(0, "Delta(D_bar)<=3 (reduced V x S_ok)");
    test_mode(1, "Co-bipartite D[K2] acyclic (reduced V x S_ok)");
    test_mode(2, "Co-bipartite |K2|<=2 (reduced V x S_ok)");
    return 0;
}
