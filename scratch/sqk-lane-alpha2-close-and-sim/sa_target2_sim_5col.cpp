#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct SimLP {
    double val;
    vector<double> w;
    double beta;
};

SimLP solve_sim_lp(int n, const vector<vector<uint8_t>>& A, const vector<int>& qsize) {
    int k = (int)qsize.size();
    int R = k;
    int C = n + 1;
    vector<double> T((R + 1) * (C + 1), 0.0);
    for (int j = 0; j < R; ++j) {
        for (int i = 0; i < n; ++i) T[j * (C + 1) + i] = A[i][j];
        T[j * (C + 1) + n] = 0.5 * n - qsize[j];
        T[j * (C + 1) + C] = 1.0;
    }
    for (int i = 0; i < n; ++i) T[R * (C + 1) + i] = -1.0;
    T[R * (C + 1) + n] = 0.0;
    T[R * (C + 1) + C] = 0.0;

    vector<int> B(R), N(C);
    iota(N.begin(), N.end(), 0);
    iota(B.begin(), B.end(), C);

    auto pivot = [&](int r, int c) {
        double inv = 1.0 / T[r * (C + 1) + c];
        for (int i = 0; i <= R; ++i) {
            if (i == r) continue;
            double factor = T[i * (C + 1) + c] * inv;
            if (fabs(factor) < 1e-14) continue;
            double* Ti = &T[i * (C + 1)];
            const double* Tr = &T[r * (C + 1)];
            for (int j = 0; j <= C; ++j) {
                if (j != c) Ti[j] -= factor * Tr[j];
            }
            Ti[c] = -factor;
        }
        double* Tr = &T[r * (C + 1)];
        for (int j = 0; j <= C; ++j) {
            if (j != c) Tr[j] *= inv;
        }
        Tr[c] = inv;
        swap(B[r], N[c]);
    };

    const double EPS = 1e-10;
    for (int iter = 0; iter < 8000; ++iter) {
        int c = -1;
        double best = -EPS;
        for (int j = 0; j < C; ++j) {
            double v = T[R * (C + 1) + j];
            if (v < best) { best = v; c = j; }
        }
        if (c == -1) break;
        int r = -1;
        double best_ratio = 1e100;
        for (int i = 0; i < R; ++i) {
            double a = T[i * (C + 1) + c];
            if (a > EPS) {
                double ratio = T[i * (C + 1) + C] / a;
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && (r == -1 || B[i] < B[r]))) {
                    best_ratio = ratio;
                    r = i;
                }
            }
        }
        if (r == -1) return {0.0, vector<double>(n, 0.0), 0.0};
        pivot(r, c);
    }

    double opt = T[R * (C + 1) + C];
    SimLP res;
    res.val = (opt > 1e-12) ? (1.0 / opt) : 1.0;
    res.w.assign(n, 0.0);
    res.beta = 0.0;
    for (int i = 0; i < R; ++i) {
        if (B[i] < n) res.w[B[i]] = max(0.0, T[i * (C + 1) + C]) * res.val;
        else if (B[i] == n) res.beta = max(0.0, T[i * (C + 1) + C]) * res.val;
    }
    return res;
}

struct Digraph {
    int n;
    uint32_t out[20];
    uint32_t in[20];
    uint32_t all_mask;

    void init(int n_) {
        n = n_;
        all_mask = (1u << n) - 1u;
        for (int i = 0; i < n; ++i) out[i] = in[i] = 0;
    }
    void set_arc(int u, int v, bool on) {
        if (on) { out[u] |= (1u << v); in[v] |= (1u << u); }
        else { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sf_sinkfree() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0 || out[i] == 0) return false;
        return true;
    }

    void enum_qks_rec(int idx, uint32_t cur, uint32_t banned, uint32_t cov2,
                      const uint32_t* npp, vector<uint32_t>& qks) const {
        if (cov2 == all_mask) qks.push_back(cur);
        for (int v = idx; v < n; ++v) {
            if ((banned >> v) & 1u) continue;
            enum_qks_rec(v + 1, cur | (1u << v), banned | out[v] | in[v] | (1u << v), cov2 | npp[v], npp, qks);
        }
    }

    vector<uint32_t> get_qks() const {
        uint32_t npp[20];
        for (int i = 0; i < n; ++i) {
            uint32_t r = out[i] | (1u << i);
            uint32_t o = out[i];
            while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
            npp[i] = r;
        }
        vector<uint32_t> qks;
        enum_qks_rec(0, 0, 0, 0, npp, qks);
        return qks;
    }

    bool has_2disj_np_cover() const {
        auto qks = get_qks();
        int k = (int)qks.size();
        vector<uint32_t> cov(k);
        for (int j = 0; j < k; ++j) {
            uint32_t c = qks[j], m = qks[j];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; c |= out[u]; }
            cov[j] = c;
        }
        for (int a = 0; a < k; ++a) {
            for (int b = a + 1; b < k; ++b) {
                if ((qks[a] & qks[b]) == 0 && (cov[a] | cov[b]) == all_mask) return true;
            }
        }
        return false;
    }

    SimLP eval_sim() const {
        auto qks = get_qks();
        int k = (int)qks.size();
        if (k == 0) return {0.0, vector<double>(n, 0.0), 0.0};
        vector<vector<uint8_t>> A(n, vector<uint8_t>(k, 0));
        vector<int> qsize(k);
        for (int j = 0; j < k; ++j) {
            qsize[j] = __builtin_popcount(qks[j]);
            uint32_t cov = qks[j], m = qks[j];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= out[u]; }
            for (int i = 0; i < n; ++i) A[i][j] = (cov >> i) & 1u;
        }
        return solve_sim_lp(n, A, qsize);
    }
};

int main() {
    mt19937_64 rng(20261204222ULL);

    cout << "=== Part A: Complete k-Partite 2-Disjoint-QK N+-Cover (k=5,6) ===\n";
    for (int k : {5, 6}) {
        int fails = 0, tested = 0;
        for (int n : {k, k + 2, k + 4, k + 6}) {
            for (int trial = 0; trial < 2000; ++trial) {
                bool allow_digons = (trial % 2 == 1);
                vector<int> col(n);
                for (int i = 0; i < k; ++i) col[i] = i;
                for (int i = k; i < n; ++i) col[i] = rng() % k;
                Digraph D; D.init(n);
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if (col[i] == col[j]) continue;
                        int r = rng() % (allow_digons ? 3 : 2);
                        if (r == 0) D.set_arc(i, j, true);
                        else if (r == 1) D.set_arc(j, i, true);
                        else { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                    }
                }
                if (!D.is_sf_sinkfree()) continue;
                tested++;
                if (!D.has_2disj_np_cover()) {
                    fails++;
                    cout << "FAIL complete " << k << "-partite n=" << n << "\n";
                }
            }
        }
        cout << "Complete " << k << "-partite: tested=" << tested << " fails=" << fails << "\n" << flush;
    }

    cout << "\n=== Part B: SA for Sim(D) on 5-col & 6-col sink-free digraphs ===\n";
    for (int chi : {5, 6}) {
        double gmin = 1.0;
        long long total = 0;
        for (int n : {7, 8, 9, 10, 11}) {
            double nmin = 1.0;
            long long nevals = 0;
            for (int rs = 0; rs < 12; ++rs) {
                bool allow_digons = (rs % 2 == 1);
                vector<int> col(n);
                for (int i = 0; i < n; ++i) col[i] = i % chi;
                Digraph D; D.init(n);
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if (col[i] == col[j]) continue;
                        int r = rng() % (allow_digons ? 5 : 4);
                        if (r == 0) D.set_arc(i, j, true);
                        else if (r == 1) D.set_arc(j, i, true);
                        else if (r == 2 && allow_digons) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                    }
                }
                for (int i = 0; i < n; ++i) {
                    if (D.in[i] == 0) {
                        int u = (i + 1) % n;
                        while (col[u] == col[i]) u = (u + 1) % n;
                        D.set_arc(u, i, true);
                    }
                    if (D.out[i] == 0) {
                        int v = (i + 1) % n;
                        while (col[v] == col[i]) v = (v + 1) % n;
                        D.set_arc(i, v, true);
                    }
                }
                SimLP cur = D.eval_sim();
                nevals++; total++;
                if (cur.val < nmin) nmin = cur.val;
                if (cur.val < gmin) gmin = cur.val;
                int steps = (n <= 9) ? 600 : 250;
                for (int st = 0; st < steps; ++st) {
                    double T = 0.04 * pow(0.02, (double)st / steps);
                    int u = rng() % n, v = rng() % n;
                    if (u == v || col[u] == col[v]) continue;
                    bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                    int mode = rng() % (allow_digons ? 4 : 3);
                    D.set_arc(u, v, false); D.set_arc(v, u, false);
                    if (mode == 0) D.set_arc(u, v, true);
                    else if (mode == 1) D.set_arc(v, u, true);
                    else if (mode == 2 && allow_digons) { D.set_arc(u, v, true); D.set_arc(v, u, true); }
                    if (!D.is_sf_sinkfree()) {
                        D.set_arc(u, v, uv); D.set_arc(v, u, vu);
                        continue;
                    }
                    SimLP nxt = D.eval_sim();
                    nevals++; total++;
                    if (nxt.val < nmin) nmin = nxt.val;
                    if (nxt.val < gmin) gmin = nxt.val;
                    double diff = nxt.val - cur.val;
                    if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / T)) {
                        cur = nxt;
                    } else {
                        D.set_arc(u, v, uv); D.set_arc(v, u, vu);
                    }
                }
            }
            cout << chi << "-col n=" << setw(2) << n << " evals=" << setw(5) << nevals
                 << " min_sim=" << fixed << setprecision(6) << nmin << "\n" << flush;
        }
        cout << chi << "-col TOTAL=" << total << " GLOBAL_MIN=" << fixed << setprecision(6) << gmin << "\n\n";
    }
    return 0;
}
