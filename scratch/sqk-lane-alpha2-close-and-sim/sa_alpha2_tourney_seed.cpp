#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct LPRes {
    double val;
    vector<double> w;
    vector<double> x;
};

LPRes solve_game_01(int m, int k, const vector<vector<uint8_t>>& A) {
    if (k == 0) return {0.0, vector<double>(m, 0.0), {}};
    int R = k, C = m;
    vector<double> T((R + 1) * (C + 1), 0.0);
    for (int j = 0; j < R; ++j) {
        for (int i = 0; i < C; ++i) T[j * (C + 1) + i] = A[i][j];
        T[j * (C + 1) + C] = 1.0;
    }
    for (int i = 0; i < C; ++i) T[R * (C + 1) + i] = -1.0;
    vector<int> B(R), N(C);
    iota(N.begin(), N.end(), 0);
    iota(B.begin(), B.end(), C);
    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r * (C + 1) + c];
        for (int i = 0; i <= R; ++i) {
            if (i == r) continue;
            double f = T[i * (C + 1) + c] * inv;
            if (fabs(f) < 1e-14) continue;
            for (int j = 0; j <= C; ++j) if (j != c) T[i * (C + 1) + j] -= f * T[r * (C + 1) + j];
            T[i * (C + 1) + c] = -f;
        }
        for (int j = 0; j <= C; ++j) if (j != c) T[r * (C + 1) + j] *= inv;
        T[r * (C + 1) + c] = inv;
        swap(B[r], N[c]);
    };
    const double EPS = 1e-10;
    for (int iter = 0; iter < 5000; ++iter) {
        int c = -1; double best = -EPS;
        for (int j = 0; j < C; ++j) if (T[R * (C + 1) + j] < best) { best = T[R * (C + 1) + j]; c = j; }
        if (c == -1) break;
        int r = -1; double br = 1e100;
        for (int i = 0; i < R; ++i) {
            double a = T[i * (C + 1) + c];
            if (a > EPS) {
                double ratio = T[i * (C + 1) + C] / a;
                if (ratio < br - 1e-12 || (fabs(ratio - br) <= 1e-12 && (r == -1 || B[i] < B[r]))) { br = ratio; r = i; }
            }
        }
        if (r == -1) return {0.0, vector<double>(m, 0.0), vector<double>(k, 0.0)};
        pivot(r, c);
    }
    double opt = T[R * (C + 1) + C];
    LPRes res;
    res.val = (opt > 1e-12) ? (1.0 / opt) : 1.0;
    res.w.assign(m, 0.0);
    for (int i = 0; i < R; ++i) if (B[i] < C) res.w[B[i]] = max(0.0, T[i * (C + 1) + C]) * res.val;
    res.x.assign(k, 0.0);
    for (int j = 0; j < C; ++j) if (N[j] >= C) res.x[N[j] - C] = max(0.0, T[R * (C + 1) + j]) * res.val;
    return res;
}

struct Digraph {
    int n;
    uint32_t out[16], in[16], all_mask;
    void init(int n_) { n = n_; all_mask = (1u << n) - 1u; for (int i = 0; i < n; ++i) out[i] = in[i] = 0; }
    void set_arc(int u, int v, bool on) {
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool adj(int u, int v) const { return ((out[u] | in[u]) >> v) & 1u; }
    bool alpha_le_2() const {
        for (int i = 0; i < n; ++i) {
            uint32_t mi = all_mask & ~(out[i] | in[i] | (1u << i));
            uint32_t m1 = mi & ~((1u << (i + 1)) - 1u);
            while (m1) {
                int j = __builtin_ctz(m1); m1 &= m1 - 1;
                uint32_t mj = mi & ~(out[j] | in[j] | (1u << j));
                if (mj & ~((1u << (j + 1)) - 1u)) return false;
            }
        }
        return true;
    }
    int non_edges() const {
        int c = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (!adj(i, j)) c++;
        return c;
    }
    LPRes eval_wlqk() const {
        uint32_t npp[16];
        for (int i = 0; i < n; ++i) {
            uint32_t r = out[i] | (1u << i), o = out[i];
            while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
            npp[i] = r;
        }
        vector<uint32_t> qks;
        for (int i = 0; i < n; ++i) if (npp[i] == all_mask) qks.push_back(1u << i);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (!adj(i, j) && (npp[i] | npp[j]) == all_mask) qks.push_back((1u << i) | (1u << j));
        int k = (int)qks.size();
        vector<vector<uint8_t>> A(n, vector<uint8_t>(k, 0));
        for (int j = 0; j < k; ++j) {
            uint32_t cov = qks[j], m = qks[j];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= out[u]; }
            for (int i = 0; i < n; ++i) A[i][j] = (cov >> i) & 1u;
        }
        return solve_game_01(n, k, A);
    }
};

int main() {
    mt19937_64 rng(20261204888ULL);
    long long total_evals = 0;
    for (int n : {7, 9, 11, 13}) {
        double min_all = 1.0, min_non_tourn = 1.0;
        int best_ne = 0;
        int restarts = (n <= 11) ? 20 : 10;
        int steps = (n <= 11) ? 1500 : 600;
        for (int rs = 0; rs < restarts; ++rs) {
            Digraph D; D.init(n);
            // Seed from circulant regular tournament C_n(1, 2, ..., (n-1)/2) or Paley
            if (rs % 2 == 0 && (n == 7 || n == 11)) {
                vector<bool> qr(n, false);
                for (int x = 1; x < n; ++x) qr[(x * x) % n] = true;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j)
                        if (i != j && qr[(j - i + n) % n]) D.set_arc(i, j, true);
            } else {
                for (int i = 0; i < n; ++i)
                    for (int d = 1; d <= (n - 1) / 2; ++d)
                        D.set_arc(i, (i + d) % n, true);
            }
            // Delete 1..4 random edges preserving alpha<=2
            int del_init = 1 + (rs % 4);
            for (int t = 0; t < del_init * 5; ++t) {
                int u = rng() % n, v = rng() % n;
                if (u == v || !D.adj(u, v)) continue;
                bool uv = (D.out[u] >> v) & 1u, vu = (D.out[v] >> u) & 1u;
                D.set_arc(u, v, false); D.set_arc(v, u, false);
                if (!D.alpha_le_2()) { D.set_arc(u, v, uv); D.set_arc(v, u, vu); }
                if (D.non_edges() >= del_init) break;
            }
            LPRes cur = D.eval_wlqk();
            total_evals++;
            min_all = min(min_all, cur.val);
            if (D.non_edges() > 0 && cur.val < min_non_tourn) { min_non_tourn = cur.val; best_ne = D.non_edges(); }

            for (int st = 0; st < steps; ++st) {
                double T = 0.02 * pow(0.02, (double)st / steps);
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool uv = (D.out[u] >> v) & 1u, vu = (D.out[v] >> u) & 1u;
                int mode = rng() % 3; // 0: u->v, 1: v->u, 2: non-edge
                D.set_arc(u, v, false); D.set_arc(v, u, false);
                if (mode == 0) D.set_arc(u, v, true);
                else if (mode == 1) D.set_arc(v, u, true);
                if (!D.alpha_le_2() || D.non_edges() == 0) {
                    D.set_arc(u, v, uv); D.set_arc(v, u, vu);
                    continue;
                }
                LPRes nxt = D.eval_wlqk();
                total_evals++;
                min_all = min(min_all, nxt.val);
                if (nxt.val < min_non_tourn) { min_non_tourn = nxt.val; best_ne = D.non_edges(); }
                if (nxt.val < 0.5 - 1e-6) {
                    cout << "COUNTEREXAMPLE FOUND at n=" << n << " val=" << fixed << setprecision(8) << nxt.val << "\n";
                    return 0;
                }
                double diff = nxt.val - cur.val;
                if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / T)) {
                    cur = nxt;
                } else {
                    D.set_arc(u, v, uv); D.set_arc(v, u, vu);
                }
            }
        }
        cout << "n=" << setw(2) << n << " tourney_val=" << fixed << setprecision(6) << (double)((n + 1) / 2) / n
             << " min_alpha2(ne>=1)=" << min_non_tourn << " (at ne=" << best_ne << ")\n" << flush;
    }
    cout << "Total evals=" << total_evals << " (0 counterexamples < 1/2)\n";
    return 0;
}
