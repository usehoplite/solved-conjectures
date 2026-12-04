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
    uint32_t Npp(uint32_t S) const { return Np(Np(S)); }
    vector<uint32_t> all_qks() const {
        uint32_t all = (1U << n) - 1;
        vector<uint32_t> qks;
        for (int i = 0; i < n; ++i) if (Npp(1U << i) == all) qks.push_back(1U << i);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) if (!adj(i, j)) {
                uint32_t m = (1U << i) | (1U << j);
                if (Npp(m) == all) qks.push_back(m);
            }
        return qks;
    }
};

double exact_wlqk(const D32& D) {
    auto qks = D.all_qks();
    int n = D.n, m = (int)qks.size();
    if (m == 0) return 0.0;
    vector<vector<double>> A(m, vector<double>(n, 0.0));
    for (int j = 0; j < m; ++j) {
        uint32_t c = D.Np(qks[j]);
        for (int v = 0; v < n; ++v) if ((c >> v) & 1U) A[j][v] = 1.0;
    }
    vector<double> b(m, 1.0), c(n, 1.0);
    auto [opt, z, y] = Simplex::solve(A, b, c);
    if (z.empty() || opt >= 1e8) return 0.0;
    if (opt <= 1e-9) return 1.0;
    return 1.0 / opt;
}

int main() {
    mt19937_64 rng(4242);
    long long total_evals = 0;
    for (int n : {6, 7, 8, 9, 10, 11}) {
        double gbest = 1.0;
        for (int rep = 0; rep < 25; ++rep) {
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
            double cur = exact_wlqk(D);
            total_evals++;
            double temp = 0.04;
            for (int st = 0; st < 800; ++st) {
                gbest = min(gbest, cur);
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
                double nxt = exact_wlqk(D);
                total_evals++;
                if (nxt <= cur || exp(-(nxt - cur) / temp) > (double)(rng() % 1000000) / 1000000.0) cur = nxt;
                else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (huv) D.add_arc(u, v); if (hvu) D.add_arc(v, u);
                }
                temp *= 0.996;
            }
        }
        cout << "SA Plain WLQK (alpha<=2, n=" << n << "): min=" << fixed << setprecision(6) << gbest << endl;
    }
    cout << "Total exact-LP SA evaluations: " << total_evals << endl;
    return 0;
}
