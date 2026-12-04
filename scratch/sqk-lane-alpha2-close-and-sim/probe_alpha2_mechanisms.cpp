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
    void init(int n_) {
        n = n_;
        all_mask = (1u << n) - 1u;
        for (int i = 0; i < n; ++i) out[i] = in[i] = 0;
    }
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

    uint32_t get_sok() const {
        uint32_t npp[16];
        for (int i = 0; i < n; ++i) {
            uint32_t r = out[i] | (1u << i), o = out[i];
            while (o) { int v = __builtin_ctz(o); o &= o - 1; r |= out[v]; }
            npp[i] = r;
        }
        uint32_t sok = 0;
        for (int u = 0; u < n; ++u) {
            if (npp[u] == all_mask) { sok |= (1u << u); continue; }
            uint32_t Mu = all_mask & ~(out[u] | in[u] | (1u << u));
            vector<int> Mlist, MQK;
            for (int v = 0; v < n; ++v) if ((Mu >> v) & 1u) {
                Mlist.push_back(v);
                if ((npp[u] | npp[v]) == all_mask) MQK.push_back(v);
            }
            if (MQK.empty()) continue;
            int mm = (int)Mlist.size(), kk = (int)MQK.size();
            vector<vector<uint8_t>> A(mm, vector<uint8_t>(kk, 0));
            for (int j = 0; j < kk; ++j) {
                uint32_t cov = out[MQK[j]] | (1u << MQK[j]);
                for (int i = 0; i < mm; ++i) A[i][j] = (cov >> Mlist[i]) & 1u;
            }
            if (solve_game_01(mm, kk, A).val >= 0.5 - 1e-9) sok |= (1u << u);
        }
        return sok;
    }
};

int main() {
    mt19937_64 rng(20261204555ULL);
    int tested = 0;
    int fail_HA = 0, fail_HA_strict = 0, fail_max_f = 0, fail_single_or_f = 0;

    for (int n : {7, 8, 9, 10}) {
        for (int trial = 0; trial < 2000; ++trial) {
            bool digons = (trial % 2 == 1);
            Digraph D; D.init(n);
            int a = n / 2;
            bool cobip = (trial % 2 == 0);
            if (cobip) {
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        bool same = (i < a && j < a) || (i >= a && j >= a);
                        int r = rng() % (same ? (digons ? 3 : 2) : (digons ? 5 : 4));
                        if (r == 0) D.set_arc(i, j, true);
                        else if (r == 1) D.set_arc(j, i, true);
                        else if (r == 2 && digons) { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                    }
            } else {
                for (int i = 0; i < n; ++i)
                    for (int j = i + 1; j < n; ++j) {
                        int r = rng() % (digons ? 3 : 2);
                        if (r == 0) D.set_arc(i, j, true);
                        else if (r == 1) D.set_arc(j, i, true);
                        else { D.set_arc(i, j, true); D.set_arc(j, i, true); }
                    }
                for (int t = 0; t < n * n; ++t) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool uv = (D.out[u] >> v) & 1u, vu = (D.out[v] >> u) & 1u;
                    D.set_arc(u, v, false); D.set_arc(v, u, false);
                    if (!D.alpha_le_2()) { D.set_arc(u, v, uv); D.set_arc(v, u, vu); }
                }
            }
            if (!D.is_sc()) continue;
            uint32_t sok = D.get_sok();
            if (sok == D.all_mask) continue;

            tested++;
            auto qks = D.get_qks();
            int k = (int)qks.size();
            vector<vector<uint8_t>> A(n, vector<uint8_t>(k, 0));
            for (int j = 0; j < k; ++j) {
                uint32_t cov = qks[j], q = qks[j];
                while (q) { int u = __builtin_ctz(q); q &= q - 1; cov |= D.out[u]; }
                for (int i = 0; i < n; ++i) A[i][j] = (cov >> i) & 1u;
            }
            LPRes res = solve_game_01(n, k, A);
            for (int wmode = 0; wmode < 3; ++wmode) {
                vector<double> w(n, 0.0);
                if (wmode == 0) {
                    w = res.w;
                } else {
                    double s = 0.0;
                    for (int i = 0; i < n; ++i) {
                        double mult = ((sok >> i) & 1u) ? 1.0 : 5.0;
                        w[i] = mult * (double)(rng() % 100 + 1);
                        s += w[i];
                    }
                    for (int i = 0; i < n; ++i) w[i] /= s;
                }
                vector<double> f(n, 0.0), phi(n, 0.0);
                for (int u = 0; u < n; ++u) {
                    uint32_t np = D.out[u] | (1u << u);
                    uint32_t Mu = D.all_mask & ~(D.out[u] | D.in[u] | (1u << u));
                    for (int v = 0; v < n; ++v) {
                        if ((np >> v) & 1u) f[u] += w[v];
                        else if ((Mu >> v) & 1u) f[u] += 0.5 * w[v];
                    }
                }
                double best_single = 0.0;
                for (int j = 0; j < k; ++j) {
                    double covw = 0.0;
                    for (int i = 0; i < n; ++i) if (A[i][j]) covw += w[i];
                    if (__builtin_popcount(qks[j]) == 1) best_single = max(best_single, covw);
                    uint32_t q = qks[j];
                    while (q) { int u = __builtin_ctz(q); q &= q - 1; phi[u] = max(phi[u], covw); }
                }
                int umax = max_element(f.begin(), f.end()) - f.begin();
                if (phi[umax] < 0.5 - 1e-9) fail_max_f++;
                bool ok_HA = false;
                for (int u = 0; u < n; ++u) if (f[u] >= 0.5 - 1e-9 && phi[u] >= 0.5 - 1e-9) ok_HA = true;
                if (!ok_HA) {
                    fail_HA++;
                    if (wmode == 0) fail_HA_strict++;
                }
                if (!ok_HA && best_single < 0.5 - 1e-9) fail_single_or_f++;
            }
        }
    }
    cout << "Tested SC alpha<=2 with S_ok != V: " << tested << " (x3 weights = " << tested * 3 << ")\n";
    cout << "  fail_max_f (argmax f(u) has Phi_w(u) < 1/2): " << fail_max_f << "\n";
    cout << "  fail_HA (no u with f(u)>=1/2 and Phi_w(u)>=1/2): " << fail_HA << " (on w*: " << fail_HA_strict << ")\n";
    cout << "  fail_single_or_f: " << fail_single_or_f << "\n";
    return 0;
}
