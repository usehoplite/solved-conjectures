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
    bool is_sc() const {
        uint32_t vis = 1u, q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt; }
        if (vis != all_mask) return false;
        vis = 1u; q = 1u;
        while (q) { int u = __builtin_ctz(q); q &= q - 1; uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt; }
        return vis == all_mask;
    }
    bool is_bcov_irred() const {
        uint32_t npp[16];
        for (int i = 0; i < n; ++i) {
            uint32_t r = out[i] | (1u << i), o = out[i];
            while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
            npp[i] = r;
        }
        for (int u = 0; u < n; ++u) {
            uint32_t Bu = all_mask & ~npp[u];
            uint32_t Mu = all_mask & ~(out[u] | in[u] | (1u << u));
            uint32_t bmask = Bu;
            while (bmask) {
                int b = __builtin_ctz(bmask); bmask &= bmask - 1;
                if (((in[b] | (1u << b)) & Mu) == 0) return false;
            }
        }
        return true;
    }
    int count_qkfree(const vector<uint32_t>& qks) const {
        uint32_t used = 0;
        for (uint32_t q : qks) used |= q;
        return n - __builtin_popcount(used);
    }
    vector<uint32_t> get_qks() const {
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
        return qks;
    }
    LPRes eval_wlqk(const vector<uint32_t>& qks) const {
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
    mt19937_64 rng(20261204999ULL);
    long long total_evals = 0;
    int max_qkfree_irred = 0;
    double min_wlqk_with_qkfree = 1.0;
    double global_min_wlqk = 1.0;

    for (int n : {8, 10, 12, 14}) {
        int n_max_qkf = 0;
        double n_min_w = 1.0;
        for (int rs = 0; rs < 15; ++rs) {
            bool digons = (rs % 2 == 1);
            Digraph D; D.init(n);
            int a = n / 2;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) {
                    bool same = (i < a && j < a) || (i >= a && j >= a);
                    int r = rng() % (same ? (digons ? 3 : 2) : (digons ? 5 : 4));
                    if (r == 0) D.set_arc(i, j, true);
                    else if (r == 1) D.set_arc(j, i, true);
                    else if (r == 2 && digons) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                }
            while (!D.is_sc()) {
                int u = rng() % n, v = rng() % n;
                if (u != v) D.set_arc(u, v, true);
            }
            auto qks = D.get_qks();
            LPRes cur = D.eval_wlqk(qks);
            int cur_qkf = D.count_qkfree(qks);
            bool cur_irr = D.is_bcov_irred();
            double cur_E = cur.val - 0.03 * cur_qkf - (cur_irr ? 0.02 : 0.0);
            total_evals++;

            int steps = (n <= 10) ? 1200 : 600;
            for (int st = 0; st < steps; ++st) {
                double T = 0.04 * pow(0.02, (double)st / steps);
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool uv = (D.out[u] >> v) & 1u, vu = (D.out[v] >> u) & 1u;
                int mode = rng() % (digons ? 4 : 3);
                D.set_arc(u, v, false); D.set_arc(v, u, false);
                if (mode == 0) D.set_arc(u, v, true);
                else if (mode == 1) D.set_arc(v, u, true);
                else if (mode == 2 && digons) { D.set_arc(u, v, true); D.set_arc(v, u, true); }
                if (!D.alpha_le_2() || !D.is_sc()) { D.set_arc(u, v, uv); D.set_arc(v, u, vu); continue; }

                auto nqks = D.get_qks();
                LPRes nxt = D.eval_wlqk(nqks);
                int nqkf = D.count_qkfree(nqks);
                bool nirr = D.is_bcov_irred();
                total_evals++;

                if (nxt.val < n_min_w) n_min_w = nxt.val;
                if (nxt.val < global_min_wlqk) global_min_wlqk = nxt.val;
                if (nirr && nqkf > n_max_qkf) n_max_qkf = nqkf;
                if (nirr && nqkf > max_qkfree_irred) max_qkfree_irred = nqkf;
                if (nirr && nqkf > 0 && nxt.val < min_wlqk_with_qkfree) min_wlqk_with_qkfree = nxt.val;
                if (nxt.val < 0.5 - 1e-6) {
                    cout << "COUNTEREXAMPLE! n=" << n << " val=" << nxt.val << "\n";
                    return 0;
                }
                double nxt_E = nxt.val - 0.03 * nqkf - (nirr ? 0.02 : 0.0);
                if (nxt_E <= cur_E || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-(nxt_E - cur_E) / T)) {
                    cur_E = nxt_E;
                } else {
                    D.set_arc(u, v, uv); D.set_arc(v, u, vu);
                }
            }
        }
        cout << "n=" << setw(2) << n << " max_qkfree_irred=" << n_max_qkf
             << " min_wlqk=" << fixed << setprecision(6) << n_min_w << "\n" << flush;
    }
    cout << "Total evals=" << total_evals << " global_min_wlqk=" << fixed << setprecision(6) << global_min_wlqk
         << " max_qkfree_irred=" << max_qkfree_irred << " min_wlqk_with_qkfree=" << min_wlqk_with_qkfree << "\n";
    return 0;
}
