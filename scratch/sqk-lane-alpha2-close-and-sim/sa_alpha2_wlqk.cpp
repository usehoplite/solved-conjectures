#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

struct LPResult {
    double val;
    vector<double> w;
    vector<double> x;
};

LPResult solve_game_01(int m, int k, const vector<vector<uint8_t>>& A) {
    int R = k;
    int C = m;
    vector<double> T((R + 1) * (C + 1), 0.0);
    for (int j = 0; j < R; ++j) {
        for (int i = 0; i < C; ++i) T[j * (C + 1) + i] = A[i][j];
        T[j * (C + 1) + C] = 1.0;
    }
    for (int i = 0; i < C; ++i) T[R * (C + 1) + i] = -1.0;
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
    for (int iter = 0; iter < 5000; ++iter) {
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
        if (r == -1) return {0.0, vector<double>(m, 0.0), vector<double>(k, 0.0)};
        pivot(r, c);
    }

    double opt = T[R * (C + 1) + C];
    LPResult res;
    res.val = (opt > 1e-12) ? (1.0 / opt) : 1.0;
    res.w.assign(m, 0.0);
    for (int i = 0; i < R; ++i) {
        if (B[i] < C) res.w[B[i]] = max(0.0, T[i * (C + 1) + C]) * res.val;
    }
    res.x.assign(k, 0.0);
    for (int j = 0; j < C; ++j) {
        if (N[j] >= C) res.x[N[j] - C] = max(0.0, T[R * (C + 1) + j]) * res.val;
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
    bool adj(int u, int v) const { return ((out[u] | in[u]) >> v) & 1u; }

    bool alpha_le_2() const {
        for (int i = 0; i < n; ++i) {
            uint32_t mi = all_mask & ~(out[i] | in[i] | (1u << i));
            uint32_t m1 = mi & ~((1u << (i + 1)) - 1u);
            while (m1) {
                int j = __builtin_ctz(m1);
                m1 &= m1 - 1;
                uint32_t mj = mi & ~(out[j] | in[j] | (1u << j));
                if (mj & ~((1u << (j + 1)) - 1u)) return false;
            }
        }
        return true;
    }

    bool is_sc() const {
        uint32_t vis = 1u, q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = out[u] & ~vis; vis |= nxt; q |= nxt;
        }
        if (vis != all_mask) return false;
        vis = 1u; q = 1u;
        while (q) {
            int u = __builtin_ctz(q); q &= q - 1;
            uint32_t nxt = in[u] & ~vis; vis |= nxt; q |= nxt;
        }
        return vis == all_mask;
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
        for (int i = 0; i < n; ++i) if (npp[i] == all_mask) qks.push_back(1u << i);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (!adj(i, j) && (npp[i] | npp[j]) == all_mask) {
                    qks.push_back((1u << i) | (1u << j));
                }
            }
        }
        return qks;
    }

    LPResult eval_wlqk() const {
        auto qks = get_qks();
        int k = (int)qks.size();
        if (k == 0) return {0.0, vector<double>(n, 0.0), {}};
        vector<vector<uint8_t>> A(n, vector<uint8_t>(k, 0));
        for (int j = 0; j < k; ++j) {
            uint32_t cov = qks[j], m = qks[j];
            while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= out[u]; }
            for (int i = 0; i < n; ++i) A[i][j] = (cov >> i) & 1u;
        }
        return solve_game_01(n, k, A);
    }
};

Digraph random_alpha2(int n, bool allow_digons, bool cobipartite, mt19937_64& rng) {
    Digraph D;
    D.init(n);
    if (cobipartite) {
        int a = n / 2;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                bool same = (i < a && j < a) || (i >= a && j >= a);
                if (same) {
                    int r = rng() % (allow_digons ? 3 : 2);
                    if (r == 0) D.set_arc(i, j, true);
                    else if (r == 1) D.set_arc(j, i, true);
                    else { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                } else {
                    int r = rng() % (allow_digons ? 5 : 4);
                    if (r == 0) D.set_arc(i, j, true);
                    else if (r == 1) D.set_arc(j, i, true);
                    else if (r == 2 && allow_digons) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                }
            }
        }
    } else {
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                int r = rng() % (allow_digons ? 3 : 2);
                if (r == 0) D.set_arc(i, j, true);
                else if (r == 1) D.set_arc(j, i, true);
                else { D.set_arc(i, j, true); D.set_arc(j, i, true); }
            }
        }
        int tries = n * n;
        for (int t = 0; t < tries; ++t) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
            D.set_arc(u, v, false); D.set_arc(v, u, false);
            if (!D.alpha_le_2()) { D.set_arc(u, v, uv); D.set_arc(v, u, vu); }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(20261204117ULL);
    double global_min = 1.0;
    Digraph bestD;
    LPResult bestRes;
    long long total_evals = 0;

    for (int n : {7, 8, 9, 10, 11, 12, 13, 14}) {
        double n_min = 1.0;
        long long n_evals = 0;
        int restarts = (n <= 10) ? 18 : (n <= 12 ? 12 : 6);
        int steps = (n <= 10) ? 1500 : (n <= 12 ? 900 : 400);

        for (int rs = 0; rs < restarts; ++rs) {
            bool allow_digons = (rs % 2 == 1);
            bool cobip = (rs % 3 == 0);
            Digraph D = random_alpha2(n, allow_digons, cobip, rng);
            while (!D.is_sc()) {
                int u = rng() % n, v = rng() % n;
                if (u != v) D.set_arc(u, v, true);
            }
            LPResult cur = D.eval_wlqk();
            n_evals++; total_evals++;
            if (cur.val < n_min) n_min = cur.val;
            if (cur.val < global_min) { global_min = cur.val; bestD = D; bestRes = cur; }

            for (int st = 0; st < steps; ++st) {
                double T = 0.04 * pow(0.02, (double)st / steps);
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool uv = D.has_arc(u, v), vu = D.has_arc(v, u);
                int mode = rng() % (allow_digons ? 4 : 3);
                D.set_arc(u, v, false); D.set_arc(v, u, false);
                if (mode == 0) D.set_arc(u, v, true);
                else if (mode == 1) D.set_arc(v, u, true);
                else if (mode == 2 && allow_digons) { D.set_arc(u, v, true); D.set_arc(v, u, true); }

                if (!D.alpha_le_2() || !D.is_sc()) {
                    D.set_arc(u, v, uv); D.set_arc(v, u, vu);
                    continue;
                }
                LPResult nxt = D.eval_wlqk();
                n_evals++; total_evals++;
                if (nxt.val < n_min) n_min = nxt.val;
                if (nxt.val < global_min) { global_min = nxt.val; bestD = D; bestRes = nxt; }

                double diff = nxt.val - cur.val;
                if (diff <= 0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-diff / T)) {
                    cur = nxt;
                } else {
                    D.set_arc(u, v, uv); D.set_arc(v, u, vu);
                }
            }
        }
        cout << "n=" << setw(2) << n << " evals=" << setw(6) << n_evals
             << " min_wlqk=" << fixed << setprecision(8) << n_min << "\n" << flush;
    }

    cout << "\nTOTAL EVALS: " << total_evals << " GLOBAL MIN: " << fixed << setprecision(10) << global_min << "\n";
    cout << "Best graph n=" << bestD.n << " arcs:\n";
    for (int u = 0; u < bestD.n; ++u) {
        cout << u << ":";
        for (int v = 0; v < bestD.n; ++v) if (bestD.has_arc(u, v)) cout << " " << v;
        cout << "\n";
    }
    cout << "Dual w*:";
    for (double wi : bestRes.w) cout << " " << fixed << setprecision(5) << wi;
    cout << "\n";
    auto qks = bestD.get_qks();
    cout << "Active QKs (" << qks.size() << " total):\n";
    for (size_t j = 0; j < qks.size(); ++j) {
        if (bestRes.x[j] > 1e-6) {
            cout << "  x=" << fixed << setprecision(5) << bestRes.x[j] << " Q={";
            bool first = true;
            for (int u = 0; u < bestD.n; ++u) if ((qks[j] >> u) & 1u) { if (!first) cout << ","; cout << u; first = false; }
            cout << "}\n";
        }
    }
    return 0;
}
