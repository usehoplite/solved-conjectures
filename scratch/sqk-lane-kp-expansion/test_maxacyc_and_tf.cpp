#include <bits/stdc++.h>
using namespace std;

struct LPSolver {
    int m, n;
    vector<int> B, N;
    vector<vector<double>> D;

    LPSolver(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c)
        : m((int)b.size()), n((int)c.size()), B(m), N(n + 1), D(m + 2, vector<double>(n + 2, 0.0)) {
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) D[i][j] = A[i][j];
            B[i] = n + i;
            D[i][n] = -1.0;
            D[i][n + 1] = b[i];
        }
        for (int j = 0; j < n; j++) {
            N[j] = j;
            D[m][j] = -c[j];
        }
        N[n] = -1;
        D[m + 1][n] = 1.0;
    }

    void pivot(int r, int s) {
        double inv = 1.0 / D[r][s];
        for (int i = 0; i < m + 2; i++) if (i != r && fabs(D[i][s]) > 1e-12) {
            double factor = D[i][s] * inv;
            for (int j = 0; j < n + 2; j++) if (j != s)
                D[i][j] -= factor * D[r][j];
        }
        for (int j = 0; j < n + 2; j++) if (j != s) D[r][j] *= inv;
        for (int i = 0; i < m + 2; i++) if (i != r) D[i][s] *= -inv;
        D[r][s] = inv;
        swap(B[r], N[s]);
    }

    bool simplex(int phase) {
        int x = (phase == 1) ? m + 1 : m;
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || D[x][j] < D[x][s] - 1e-11 || (fabs(D[x][j] - D[x][s]) <= 1e-11 && N[j] < N[s]))
                    s = j;
            }
            if (D[x][s] >= -1e-11) return true;
            int r = -1;
            for (int i = 0; i < m; i++) {
                if (D[i][s] <= 1e-11) continue;
                if (r == -1 || D[i][n + 1] / D[i][s] < D[r][n + 1] / D[r][s] - 1e-11 ||
                    (fabs(D[i][n + 1] / D[i][s] - D[r][n + 1] / D[r][s]) <= 1e-11 && B[i] < B[r]))
                    r = i;
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    }

    double solve(vector<double>& x) {
        int r = 0;
        for (int i = 1; i < m; i++) if (D[i][n + 1] < D[r][n + 1]) r = i;
        if (D[r][n + 1] < -1e-11) {
            pivot(r, n);
            if (!simplex(1) || D[m + 1][n + 1] < -1e-9) return -1e18;
            for (int i = 0; i < m; i++) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; j++)
                    if (s == -1 || D[i][j] < D[i][s] - 1e-11 || (fabs(D[i][j] - D[i][s]) <= 1e-11 && N[j] < N[s]))
                        s = j;
                pivot(i, s);
            }
        }
        if (!simplex(2)) return 1e18;
        x.assign(n, 0.0);
        for (int i = 0; i < m; i++) if (B[i] < n) x[B[i]] = D[i][n + 1];
        return D[m][n + 1];
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
};

// Unique 1-kernel of an acyclic induced subgraph D[S]
uint32_t acyclic_kernel(const Digraph& D, uint32_t S) {
    uint32_t rem = S, K = 0;
    while (rem) {
        uint32_t src = 0, tmp = rem;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            if ((D.in[u] & rem) == 0) src |= (1u << u);
            tmp &= tmp - 1;
        }
        K |= src;
        rem &= ~(src | D.out_nb(src));
    }
    return K;
}

// Get all inclusion-maximal acyclic sets and their unique 1-kernels
vector<uint32_t> get_max_acyc_kernels(const Digraph& D) {
    int N = 1 << D.n;
    vector<uint8_t> ac(N, 0);
    ac[0] = 1;
    for (uint32_t S = 1; S < (uint32_t)N; S++) {
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            if ((D.in[u] & S) == 0 && ac[S ^ (1u << u)]) { ac[S] = 1; break; }
            tmp &= tmp - 1;
        }
    }
    vector<uint32_t> qks;
    for (uint32_t S = 1; S < (uint32_t)N; S++) {
        if (!ac[S]) continue;
        bool maximal = true;
        for (int u = 0; u < D.n; u++) {
            if (!((S >> u) & 1) && ac[S | (1u << u)]) { maximal = false; break; }
        }
        if (maximal) {
            qks.push_back(acyclic_kernel(D, S));
        }
    }
    sort(qks.begin(), qks.end());
    qks.erase(unique(qks.begin(), qks.end()), qks.end());
    return qks;
}

double val_of_family(const Digraph& D, const vector<uint32_t>& fam) {
    int n = D.n;
    vector<uint32_t> covs;
    covs.reserve(fam.size());
    for (uint32_t Q : fam) covs.push_back(Q | D.out_nb(Q));
    sort(covs.begin(), covs.end());
    covs.erase(unique(covs.begin(), covs.end()), covs.end());
    vector<uint32_t> mc;
    for (size_t i = 0; i < covs.size(); i++) {
        bool sub = false;
        for (size_t j = 0; j < covs.size(); j++)
            if (i != j && (covs[i] & covs[j]) == covs[i]) { sub = true; break; }
        if (!sub) mc.push_back(covs[i]);
    }
    int m = 2 + (int)mc.size();
    vector<vector<double>> A(m, vector<double>(n + 1, 0.0));
    vector<double> b(m, 0.0), c(n + 1, 0.0);
    c[n] = -1.0;
    for (int j = 0; j < n; j++) { A[0][j] = 1.0; A[1][j] = -1.0; }
    b[0] = 1.0; b[1] = -1.0;
    for (size_t idx = 0; idx < mc.size(); idx++) {
        for (int j = 0; j < n; j++) if ((mc[idx] >> j) & 1) A[2 + idx][j] = 1.0;
        A[2 + idx][n] = -1.0;
    }
    LPSolver lp(A, b, c);
    vector<double> x;
    return -lp.solve(x);
}

int main() {
    cout << fixed << setprecision(6);
    mt19937 rng(777);

    cout << "=== Testing Q_maxAcyc(D) LP value across random oriented & general digraphs ===" << endl;
    for (int n = 5; n <= 10; n++) {
        double min_v = 1.0;
        int fail = 0;
        int trials = (n <= 8) ? 500 : 150;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            double p = 0.25 + 0.65 * (t % 8) / 8.0;
            bool allow_2cyc = (t % 3 == 0);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    if (allow_2cyc) {
                        if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
                        if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(j, i);
                    } else {
                        if (uniform_real_distribution<double>(0,1)(rng) < p) {
                            if (rng() & 1) D.add_arc(i, j); else D.add_arc(j, i);
                        }
                    }
                }
            auto qm = get_max_acyc_kernels(D);
            double v = val_of_family(D, qm);
            if (v < min_v) min_v = v;
            if (v < 0.5 - 1e-6) fail++;
        }
        cout << "n=" << setw(2) << n << " (" << trials << " trials): min val(Q_maxAcyc)=" << min_v
             << "  failures (<0.5)=" << fail << endl;
    }

    // Also test on C3, C5, C9(1,4), Paley_7, Paley_11, and a graph with 2-cycles (K4_sym)!
    auto paley = [](int p) {
        Digraph D(p);
        vector<bool> qr(p, false);
        for (int x = 1; x < p; x++) qr[(x * x) % p] = true;
        for (int i = 0; i < p; i++) for (int s = 1; s < p; s++) if (qr[s]) D.add_arc(i, (i + s) % p);
        return D;
    };
    auto circulant = [](int n, vector<int> S) {
        Digraph D(n);
        for (int i = 0; i < n; i++) for (int s : S) D.add_arc(i, (i + s) % n);
        return D;
    };
    vector<pair<string, Digraph>> named = {
        {"C5", circulant(5, {1})},
        {"C9(1,4)", circulant(9, {1, 4})},
        {"Paley_7", paley(7)},
        {"Paley_11", paley(11)},
        {"C11(1,2,4)", circulant(11, {1, 2, 4})},
    };
    for (auto& [name, D] : named) {
        auto qm = get_max_acyc_kernels(D);
        double v = val_of_family(D, qm);
        cout << setw(12) << name << " |Q_maxAcyc|=" << setw(4) << qm.size() << " val=" << v << endl;
    }

    return 0;
}
