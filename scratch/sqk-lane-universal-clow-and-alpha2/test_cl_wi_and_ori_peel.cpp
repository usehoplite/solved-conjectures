#include <bits/stdc++.h>
using namespace std;

// ========== PART A: Weighted Chvatal-Lovasz Induction on alpha<=2 ==========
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
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1U; }
    bool adj(int u, int v) const { return has_arc(u, v) || has_arc(v, u); }
    uint32_t Np(uint32_t S) const {
        uint32_t r = S, t = S;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; r |= out[u]; }
        return r;
    }
    uint32_t Npp(uint32_t S) const { return Np(Np(S)); }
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

pair<double, vector<double>> exact_wlqk(const D32& D, const vector<uint32_t>& qks) {
    int n = D.n, m = (int)qks.size();
    if (m == 0) return {0.0, vector<double>(n, 1.0 / n)};
    vector<vector<double>> A(m, vector<double>(n, 0.0));
    for (int j = 0; j < m; ++j) {
        uint32_t c = D.Np(qks[j]);
        for (int v = 0; v < n; ++v) if ((c >> v) & 1U) A[j][v] = 1.0;
    }
    vector<double> b(m, 1.0), c(n, 1.0);
    auto [opt, z, y] = Simplex::solve(A, b, c);
    if (z.empty() || opt >= 1e8) return {0.0, vector<double>(n, 1.0 / n)};
    vector<double> w(n);
    for (int v = 0; v < n; ++v) w[v] = z[v] / opt;
    return {1.0 / opt, w};
}

// Test CL-WI: for (D, w), does there exist u in V such that EVERY Q' in Q(D - N^+[u]) with
// w(N^+_{H_u}[Q']) >= 0.5 * w(H_u) lifts via Chvatal-Lovasz to Q in Q(D) with w(N^+_D[Q]) >= 0.5?
bool test_cl_wi_exists_u(const D32& D, const vector<double>& w) {
    uint32_t all = (1U << D.n) - 1;
    auto wt = [&](uint32_t mask) {
        double s = 0;
        while (mask) { int x = __builtin_ctz(mask); mask &= mask - 1; s += w[x]; }
        return s;
    };
    for (int u = 0; u < D.n; ++u) {
        uint32_t Npu = (1U << u) | D.out[u];
        uint32_t Hu = all & ~Npu;
        if (Hu == 0) {
            // u is a universal out-vertex => {u} covers 100%!
            return true;
        }
        double wHu = wt(Hu);
        auto qks_H = D.qks_in(Hu);
        bool u_ok = true;
        for (uint32_t Qp : qks_H) {
            double covH = wt(D.Np(Qp) & Hu);
            if (covH >= 0.5 * wHu - 1e-7) {
                uint32_t Q = (Qp & D.in[u]) ? Qp : (Qp | (1U << u));
                if (wt(D.Np(Q)) < 0.5 - 1e-6) { u_ok = false; break; }
            }
        }
        if (u_ok) return true;
    }
    return false;
}

// Also test: what if we pick u = argmin_v (w(N^+(v)) - w(v))?
bool test_cl_wi_min_u(const D32& D, const vector<double>& w) {
    uint32_t all = (1U << D.n) - 1;
    auto wt = [&](uint32_t mask) {
        double s = 0;
        while (mask) { int x = __builtin_ctz(mask); mask &= mask - 1; s += w[x]; }
        return s;
    };
    int best_u = 0; double best_val = 1e9;
    for (int u = 0; u < D.n; ++u) {
        double val = wt(D.out[u]) - w[u];
        if (val < best_val) { best_val = val; best_u = u; }
    }
    uint32_t Npu = (1U << best_u) | D.out[best_u];
    uint32_t Hu = all & ~Npu;
    if (Hu == 0) return true;
    double wHu = wt(Hu);
    for (uint32_t Qp : D.qks_in(Hu)) {
        if (wt(D.Np(Qp) & Hu) >= 0.5 * wHu - 1e-7) {
            uint32_t Q = (Qp & D.in[best_u]) ? Qp : (Qp | (1U << best_u));
            if (wt(D.Np(Q)) < 0.5 - 1e-6) return false;
        }
    }
    return true;
}

int main() {
    mt19937_64 rng(555);
    int total = 0, fail_exists = 0, fail_minu = 0;
    for (int trial = 0; trial < 2000; ++trial) {
        int n = 6 + (trial % 6);
        bool ori = (trial % 2 == 0);
        bool c5 = ((trial / 2) % 2 == 0);
        D32 D(n);
        auto add_pair = [&](int u, int v) {
            if (ori) { if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u); }
            else { int r = rng() % 3; if (r == 0) D.add_arc(u, v); else if (r == 1) D.add_arc(v, u); else { D.add_arc(u, v); D.add_arc(v, u); } }
        };
        if (c5) {
            for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) {
                int d = ((j % 5) - (i % 5) + 5) % 5;
                if (d == 0 || d == 2 || d == 3 || (rng() % 3 == 0)) add_pair(i, j);
            }
        } else {
            int n1 = 2 + (rng() % (n - 3));
            for (int i = 0; i < n1; ++i) for (int j = i + 1; j < n1; ++j) add_pair(i, j);
            for (int i = n1; i < n; ++i) for (int j = i + 1; j < n; ++j) add_pair(i, j);
            int dens = 15 + (rng() % 75);
            for (int i = 0; i < n1; ++i) for (int j = n1; j < n; ++j) if ((int)(rng() % 100) < dens) add_pair(i, j);
        }
        auto qks = D.qks_in((1U << n) - 1);
        auto [val, w] = exact_wlqk(D, qks);
        total++;
        if (!test_cl_wi_exists_u(D, w)) fail_exists++;
        if (!test_cl_wi_min_u(D, w)) fail_minu++;
    }
    cout << "CL-WI on " << total << " alpha<=2 digraphs (worst-case exact dual w*):" << endl;
    cout << "  Exists u (universal CL-WI): fails = " << fail_exists << " / " << total << endl;
    cout << "  min_u (w(N^+(u))-w(u)):     fails = " << fail_minu << " / " << total << endl;
    return 0;
}
