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

    // Check Hypothesis HA on a given weight w:
    // return max_{u : f(u) >= 0.5} Phi_w(u).
    double eval_HA(const vector<double>& w, const vector<uint32_t>& qks) const {
        vector<double> f(n, 0.0), phi(n, 0.0);
        for (int u = 0; u < n; ++u) {
            uint32_t np = out[u] | (1u << u);
            uint32_t Mu = all_mask & ~(out[u] | in[u] | (1u << u));
            for (int v = 0; v < n; ++v) {
                if ((np >> v) & 1u) f[u] += w[v];
                else if ((Mu >> v) & 1u) f[u] += 0.5 * w[v];
            }
        }
        for (uint32_t q : qks) {
            uint32_t cov = q, m = q;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; cov |= out[u]; }
            double cw = 0.0;
            for (int i = 0; i < n; ++i) if ((cov >> i) & 1u) cw += w[i];
            m = q;
            while (m) { int u = __builtin_ctz(m); m &= m - 1; phi[u] = max(phi[u], cw); }
        }
        double best = 0.0;
        for (int u = 0; u < n; ++u) if (f[u] >= 0.5 - 1e-12) best = max(best, phi[u]);
        return best;
    }

    // Check Hypothesis H-MaxCov (Even Stronger!):
    // Let S_pos = {u : f(u) >= 1/2}. Solve the LP ONLY using QKs that intersect S_pos?
    // Wait: S_pos depends on w! To test if there exists (D, w) with HA < 0.5,
    // we can optimize BOTH D and w by SA!
    // Even better: for fixed D, if we pick ANY subset S <= V such that we force f(u) < 0.5 for all u in S
    // and Phi_w(u) < 0.5 for all u not in S, that's a SINGLE LINEAR PROGRAM!
    // Let's test via direct SA over (D, w)!
};

int main() {
    mt19937_64 rng(20261204666ULL);
    double global_min_HA = 1.0;
    int ce_HA = 0;
    long long evals = 0;

    for (int n : {7, 8, 9, 10, 11, 12}) {
        double n_min = 1.0;
        for (int rs = 0; rs < 40; ++rs) {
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
            vector<double> w(n, 1.0 / n);
            auto qks = D.get_qks();
            double cur = D.eval_HA(w, qks);
            evals++;
            n_min = min(n_min, cur);
            global_min_HA = min(global_min_HA, cur);

            for (int st = 0; st < 1500; ++st) {
                double T = 0.05 * pow(0.01, (double)st / 1500.0);
                if (rng() % 2 == 0) {
                    // Perturb w
                    vector<double> nw = w;
                    int idx = rng() % n;
                    double delta = uniform_real_distribution<double>(-0.15, 0.15)(rng);
                    nw[idx] = max(0.0, nw[idx] + delta);
                    double s = accumulate(nw.begin(), nw.end(), 0.0);
                    if (s < 1e-9) continue;
                    for (double& x : nw) x /= s;
                    double nxt = D.eval_HA(nw, qks);
                    evals++;
                    n_min = min(n_min, nxt);
                    global_min_HA = min(global_min_HA, nxt);
                    if (nxt < 0.5 - 1e-6) {
                        ce_HA++;
                        cout << "FOUND HA CE! n=" << n << " val=" << fixed << setprecision(6) << nxt << "\n";
                        break;
                    }
                    if (nxt <= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-(nxt - cur) / T)) {
                        w = nw; cur = nxt;
                    }
                } else {
                    // Perturb D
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
                    double nxt = D.eval_HA(w, nqks);
                    evals++;
                    n_min = min(n_min, nxt);
                    global_min_HA = min(global_min_HA, nxt);
                    if (nxt < 0.5 - 1e-6) {
                        ce_HA++;
                        cout << "FOUND HA CE! n=" << n << " val=" << fixed << setprecision(6) << nxt << "\n";
                        break;
                    }
                    if (nxt <= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-(nxt - cur) / T)) {
                        qks = nqks; cur = nxt;
                    } else {
                        D.set_arc(u, v, uv); D.set_arc(v, u, vu);
                    }
                }
            }
            if (ce_HA >= 3) break;
        }
        cout << "n=" << setw(2) << n << " min_HA=" << fixed << setprecision(6) << n_min << " ce_HA=" << ce_HA << "\n" << flush;
        if (ce_HA >= 3) break;
    }
    cout << "Total evals=" << evals << " global_min_HA=" << fixed << setprecision(6) << global_min_HA << " ce_HA=" << ce_HA << "\n";
    return 0;
}
