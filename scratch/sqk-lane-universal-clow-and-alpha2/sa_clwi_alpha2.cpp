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

struct D32 {
    int n;
    vector<uint32_t> out, in;
    D32(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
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
    vector<uint32_t> qks_in(uint32_t mask) const {
        vector<uint32_t> res;
        vector<int> verts;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1U) verts.push_back(i);
        auto is_qk_in = [&](uint32_t Q) {
            uint32_t r1 = Q, t = Q;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; r1 |= (out[u] & mask); }
            uint32_t r2 = r1; t = r1;
            while (t) { int u = __builtin_ctz(t); t &= t - 1; r2 |= (out[u] & mask); }
            return (r2 & mask) == mask;
        };
        for (int a : verts) if (is_qk_in(1U << a)) res.push_back(1U << a);
        for (size_t i = 0; i < verts.size(); ++i)
            for (size_t j = i + 1; j < verts.size(); ++j)
                if (!adj(verts[i], verts[j])) {
                    uint32_t Q = (1U << verts[i]) | (1U << verts[j]);
                    if (is_qk_in(Q)) res.push_back(Q);
                }
        return res;
    }
};

// For a given (D, w), compute the BEST u in V:
// score(u) = min_{Q' in Q(H_u) with w(N^+_{H_u}[Q']) >= 0.5*w(H_u)} w(N^+_D[lift(Q')])
// Returns max_{u in V} score(u). If < 0.5, CL-WI fails for (D, w)!
double cl_wi_score(const D32& D, const vector<double>& w) {
    uint32_t all = (1U << D.n) - 1;
    auto wt = [&](uint32_t mask) {
        double s = 0;
        while (mask) { int x = __builtin_ctz(mask); mask &= mask - 1; s += w[x]; }
        return s;
    };
    double best_u_sc = 0.0;
    for (int u = 0; u < D.n; ++u) {
        uint32_t Npu = (1U << u) | D.out[u];
        uint32_t Hu = all & ~Npu;
        if (Hu == 0) return 1.0;
        double wHu = wt(Hu);
        double u_min = 1.0;
        for (uint32_t Qp : D.qks_in(Hu)) {
            if (wt(D.Np(Qp) & Hu) >= 0.5 * wHu - 1e-7) {
                uint32_t Q = (Qp & D.in[u]) ? Qp : (Qp | (1U << u));
                u_min = min(u_min, wt(D.Np(Q)));
            }
        }
        best_u_sc = max(best_u_sc, u_min);
    }
    return best_u_sc;
}

// Also test: what about RANDOM weight vectors w (not just dual w* of full WLQK!) on random + SA alpha<=2 graphs?
// Even better: on a fixed graph D, run SA over BOTH (D, w) simultaneously to minimize cl_wi_score(D, w)!
int main() {
    mt19937_64 rng(8888);
    for (int n : {6, 7, 8, 9, 10}) {
        double gbest = 1.0;
        for (int rep = 0; rep < 20; ++rep) {
            D32 D(n);
            int n1 = n / 2;
            for (int i = 0; i < n1; ++i) for (int j = i + 1; j < n1; ++j) {
                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
            for (int i = n1; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
            for (int i = 0; i < n1; ++i) for (int j = n1; j < n; ++j) if (rng() % 2 == 0) {
                if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
            }
            vector<double> w(n, 1.0 / n);
            double cur = cl_wi_score(D, w);
            double temp = 0.05;
            for (int st = 0; st < 1000; ++st) {
                gbest = min(gbest, cur);
                if (gbest < 0.499) break;
                if (rng() % 2 == 0) {
                    // perturb w
                    int a = rng() % n, b = rng() % n; if (a == b) continue;
                    double old_a = w[a], old_b = w[b];
                    double delta = ((double)(rng() % 1000) / 1000.0) * min(0.15, w[a]);
                    w[a] -= delta; w[b] += delta;
                    double nxt = cl_wi_score(D, w);
                    if (nxt <= cur || exp(-(nxt - cur) / temp) > (double)(rng() % 1000000) / 1000000.0) cur = nxt;
                    else { w[a] = old_a; w[b] = old_b; }
                } else {
                    // perturb D
                    int u = rng() % n, v = rng() % n; if (u == v) continue;
                    bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                    int mv = rng() % 3;
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (mv == 0) D.add_arc(u, v); else if (mv == 1) D.add_arc(v, u);
                    if (!D.is_alpha2()) {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (huv) D.add_arc(u, v); if (hvu) D.add_arc(v, u);
                        continue;
                    }
                    double nxt = cl_wi_score(D, w);
                    if (nxt <= cur || exp(-(nxt - cur) / temp) > (double)(rng() % 1000000) / 1000000.0) cur = nxt;
                    else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (huv) D.add_arc(u, v); if (hvu) D.add_arc(v, u);
                    }
                }
                temp *= 0.996;
            }
            if (gbest < 0.499) break;
        }
        cout << "SA CL-WI (alpha<=2, joint D+w, n=" << n << "): min_best_u=" << gbest << endl;
    }
    return 0;
}
