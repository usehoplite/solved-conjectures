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

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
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

double eval_h2_graph(const Digraph& D, bool require_king_B, bool only_single_king_b, uint32_t& worst_I, vector<double>& worst_w) {
    int n = D.n;
    uint32_t all = (1U << n) - 1;
    auto qks = D.all_qks();
    vector<uint32_t> all_is;
    for (int i = 0; i < n; ++i) {
        all_is.push_back(1U << i);
        for (int j = i + 1; j < n; ++j) if (!D.adj(i, j)) all_is.push_back((1U << i) | (1U << j));
    }
    double best_min = 1.0;
    for (uint32_t I : all_is) {
        uint32_t B = all & ~D.Npp(I);
        if (B == 0) continue;
        bool has_2qk_B = false;
        for (uint32_t Q : qks) if (__builtin_popcount(Q) == 2 && (Q & ~B) == 0) { has_2qk_B = true; break; }
        if (has_2qk_B) continue;
        uint32_t kings_B = 0;
        for (int b = 0; b < n; ++b) if ((B >> b) & 1U) {
            uint32_t r1 = (1U << b) | (D.out[b] & B);
            uint32_t r2 = r1, t = r1;
            while (t) { int a = __builtin_ctz(t); t &= t - 1; r2 |= (D.out[a] & B); }
            if ((r2 & B) == B) kings_B |= (1U << b);
        }
        // Test either all kings_B together, or a specific king b
        vector<uint32_t> targets;
        if (only_single_king_b) {
            uint32_t t = kings_B;
            while (t) { int b = __builtin_ctz(t); t &= t - 1; targets.push_back(1U << b); }
        } else {
            targets.push_back(require_king_B ? kings_B : B);
        }
        for (uint32_t tmask : targets) {
            vector<uint32_t> qsub;
            for (uint32_t Q : qks) if (Q & tmask) qsub.push_back(Q);
            uint32_t covI = D.Np(I);
            int rows = 2 + (int)all_is.size() + (int)qsub.size();
            vector<vector<double>> A(rows, vector<double>(n + 1, 0.0));
            vector<double> b(rows, 0.0), c(n + 1, 0.0);
            c[n] = -1.0;
            for (int i = 0; i < n; ++i) { A[0][i] = 1.0; A[1][i] = -1.0; }
            b[0] = 1.0; b[1] = -1.0;
            int r = 2;
            for (uint32_t J : all_is) {
                uint32_t covJ = D.Np(J);
                for (int i = 0; i < n; ++i)
                    A[r][i] = (((covJ >> i) & 1U) ? 1.0 : 0.0) - (((covI >> i) & 1U) ? 1.0 : 0.0);
                r++;
            }
            for (uint32_t Q : qsub) {
                uint32_t covQ = D.Np(Q);
                for (int i = 0; i < n; ++i) if ((covQ >> i) & 1U) A[r][i] = 1.0;
                A[r][n] = -1.0;
                r++;
            }
            auto [opt, x, y] = Simplex::solve(A, b, c);
            if (x.empty() || opt < -1e8) continue;
            double val = -opt;
            if (val < best_min) {
                best_min = val;
                worst_I = I;
                worst_w.assign(x.begin(), x.begin() + n);
            }
        }
    }
    return best_min;
}

int main() {
    mt19937_64 rng(314159);
    for (int mode = 0; mode < 2; ++mode) {
        // mode 0: H2 (some king of D[B(I*)]), mode 1: H2-strong (EVERY king of D[B(I*)])
        cout << "=== SA Attack on " << (mode == 0 ? "H2 (some king of D[B(I*)])" : "H2-STRONG (every king of D[B(I*)])") << " ===" << endl;
        for (int n : {6, 7, 8, 9}) {
            double gbest = 1.0;
            Digraph best_D(n);
            uint32_t best_I = 0; vector<double> best_w;
            for (int rep = 0; rep < 15; ++rep) {
                // Start from random alpha<=2
                Digraph D(n);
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
                uint32_t wi = 0; vector<double> ww;
                double cur = eval_h2_graph(D, true, mode == 1, wi, ww);
                double temp = 0.04;
                for (int st = 0; st < 250; ++st) {
                    if (cur < gbest) { gbest = cur; best_D = D; best_I = wi; best_w = ww; }
                    if (gbest < 0.499) break;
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
                    double nxt = eval_h2_graph(D, true, mode == 1, wi, ww);
                    if (nxt <= cur || exp(-(nxt - cur) / temp) > (double)(rng() % 1000000) / 1000000.0) cur = nxt;
                    else {
                        D.rem_arc(u, v); D.rem_arc(v, u);
                        if (huv) D.add_arc(u, v); if (hvu) D.add_arc(v, u);
                    }
                    temp *= 0.985;
                }
                if (gbest < 0.499) break;
            }
            cout << "  n=" << n << " min_val=" << gbest;
            if (gbest < 0.499) {
                cout << " [CE FOUND! I=" << best_I << " w=(";
                for (int i = 0; i < n; ++i) cout << (i?",":"") << fixed << setprecision(3) << best_w[i];
                cout << ")]";
            }
            cout << endl;
        }
    }
    return 0;
}
