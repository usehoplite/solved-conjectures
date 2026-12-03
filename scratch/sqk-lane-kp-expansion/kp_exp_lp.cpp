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
    vector<uint32_t> out;
    vector<uint32_t> in;
    Digraph(int n_) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0;
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            res |= out[u];
            tmp &= tmp - 1;
        }
        return res;
    }
};

bool has_1kernel_impl(const Digraph& D, uint32_t avail, uint32_t uncov) {
    if (uncov == 0) return true;
    int best_cnt = 1e9;
    uint32_t best_cands = 0;
    uint32_t tmp = uncov;
    while (tmp) {
        int u = __builtin_ctz(tmp);
        uint32_t cands = ((1u << u) | D.in[u]) & avail;
        int cnt = __builtin_popcount(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        tmp &= tmp - 1;
    }
    while (best_cands) {
        int w = __builtin_ctz(best_cands);
        best_cands &= best_cands - 1;
        uint32_t next_avail = avail & ~((1u << w) | D.out[w] | D.in[w]);
        uint32_t next_uncov = uncov & ~((1u << w) | D.out[w]);
        if (has_1kernel_impl(D, next_avail, next_uncov)) return true;
    }
    return false;
}

vector<uint32_t> get_kp_sets(const Digraph& D) {
    int N = 1 << D.n;
    vector<uint8_t> kp(N, 0);
    kp[0] = 1;
    vector<uint32_t> res;
    for (uint32_t S = 1; S < (uint32_t)N; S++) {
        bool sub_ok = true;
        uint32_t tmp = S;
        while (tmp) {
            uint32_t lsb = tmp & -tmp;
            if (!kp[S ^ lsb]) { sub_ok = false; break; }
            tmp ^= lsb;
        }
        if (sub_ok && has_1kernel_impl(D, S, S)) {
            kp[S] = 1;
            res.push_back(S);
        }
    }
    return res;
}

vector<uint32_t> get_acyclic_sets(const Digraph& D) {
    int N = 1 << D.n;
    vector<uint8_t> ac(N, 0);
    ac[0] = 1;
    vector<uint32_t> res;
    for (uint32_t S = 1; S < (uint32_t)N; S++) {
        bool ok = false;
        uint32_t tmp = S;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            if ((D.in[u] & S) == 0) {
                if (ac[S ^ (1u << u)]) { ok = true; break; }
            }
            tmp &= tmp - 1;
        }
        if (ok) {
            ac[S] = 1;
            res.push_back(S);
        }
    }
    return res;
}

pair<double, vector<double>> solve_exp_lp(const Digraph& D, const vector<uint32_t>& F) {
    int n = D.n;
    vector<uint32_t> active;
    vector<uint8_t> in_active(F.size(), 0);
    for (size_t i = 0; i < F.size(); i++) {
        if (__builtin_popcount(F[i]) == 1) {
            active.push_back(F[i]);
            in_active[i] = 1;
        }
    }
    vector<double> f(n, 1.0 / n);
    double eps = -1.0;

    for (int iter = 0; iter < 500; iter++) {
        int m = 2 + (int)active.size();
        vector<vector<double>> A(m, vector<double>(n + 1, 0.0));
        vector<double> b(m, 0.0);
        vector<double> c(n + 1, 0.0);
        c[n] = 1.0;
        for (int j = 0; j < n; j++) A[0][j] = 1.0;
        b[0] = 1.0;
        for (int j = 0; j < n; j++) A[1][j] = -1.0;
        b[1] = -1.0;
        for (size_t idx = 0; idx < active.size(); idx++) {
            uint32_t S = active[idx];
            uint32_t B = D.out_nb(S) & ~S;
            for (int v = 0; v < n; v++) {
                if ((S >> v) & 1) A[2 + idx][v] = 1.0;
                else if ((B >> v) & 1) A[2 + idx][v] = -1.0;
            }
            A[2 + idx][n] = 1.0;
            b[2 + idx] = 1.0;
        }
        LPSolver lp(A, b, c);
        vector<double> x;
        double val = lp.solve(x);
        eps = val - 1.0;
        for (int j = 0; j < n; j++) f[j] = x[j];

        double worst = eps;
        int worst_i = -1;
        for (size_t i = 0; i < F.size(); i++) {
            if (in_active[i]) continue;
            uint32_t S = F[i];
            uint32_t B = D.out_nb(S) & ~S;
            double diff = 0.0;
            uint32_t tmp = B;
            while (tmp) { diff += f[__builtin_ctz(tmp)]; tmp &= tmp - 1; }
            tmp = S;
            while (tmp) { diff -= f[__builtin_ctz(tmp)]; tmp &= tmp - 1; }
            if (diff < worst - 1e-9) {
                worst = diff;
                worst_i = (int)i;
            }
        }
        if (worst_i == -1) break;
        active.push_back(F[worst_i]);
        in_active[worst_i] = 1;
    }
    return {eps, f};
}

Digraph paley(int p) {
    Digraph D(p);
    vector<bool> qr(p, false);
    for (int x = 1; x < p; x++) qr[(x * x) % p] = true;
    for (int i = 0; i < p; i++)
        for (int s = 1; s < p; s++)
            if (qr[s]) D.add_arc(i, (i + s) % p);
    return D;
}

Digraph circulant(int n, const vector<int>& S) {
    Digraph D(n);
    for (int i = 0; i < n; i++)
        for (int s : S)
            D.add_arc(i, (i + s) % n);
    return D;
}

int main() {
    cout << fixed << setprecision(6);

    {
        vector<pair<string, Digraph>> named = {
            {"Paley_7", paley(7)},
            {"Paley_11", paley(11)},
            {"CyclicT_5", circulant(5, {1, 2})},
            {"CyclicT_7", circulant(7, {1, 2, 3})},
            {"CyclicT_9", circulant(9, {1, 2, 3, 4})},
            {"C9(1,4)", circulant(9, {1, 4})},
            {"C7(1,2)", circulant(7, {1, 2})},
            {"C8(1,2,3)", circulant(8, {1, 2, 3})},
            {"C10(1,2,4)", circulant(10, {1, 2, 4})},
            {"C11(1,2,4)", circulant(11, {1, 2, 4})},
        };
        cout << "=== Named Digraphs (KP-Exp_0 vs Acyc-Exp) ===" << endl;
        for (auto& [name, D] : named) {
            auto ac = get_acyclic_sets(D);
            auto kp = get_kp_sets(D);
            auto [ea, fa] = solve_exp_lp(D, ac);
            auto [ek, fk] = solve_exp_lp(D, kp);
            cout << setw(16) << name << " n=" << setw(2) << D.n
                 << " |Acyc|=" << setw(4) << ac.size() << " eps_acyc=" << setw(9) << ea
                 << " |KP|=" << setw(4) << kp.size() << " eps_kp=" << setw(9) << ek << endl;
        }
    }

    cout << "\n=== Exhaustive Tournaments n=3..6 ===" << endl;
    for (int n = 3; n <= 6; n++) {
        int m = n * (n - 1) / 2;
        vector<pair<int,int>> pairs;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                pairs.push_back({i, j});
        double max_eps = -1e9;
        int pos_cnt = 0;
        for (uint32_t mask = 0; mask < (1u << m); mask++) {
            Digraph D(n);
            for (int e = 0; e < m; e++) {
                if ((mask >> e) & 1) D.add_arc(pairs[e].first, pairs[e].second);
                else D.add_arc(pairs[e].second, pairs[e].first);
            }
            bool ok = true;
            for (int i = 0; i < n; i++) if (D.out[i] == 0) { ok = false; break; }
            if (!ok) continue;
            auto ac = get_acyclic_sets(D);
            auto [ea, fa] = solve_exp_lp(D, ac);
            if (ea > max_eps) max_eps = ea;
            if (ea > 1e-7) pos_cnt++;
        }
        cout << "Tournaments n=" << n << " (total=" << (1u << m) << "): max eps_acyc=" << max_eps
             << ", feasible count=" << pos_cnt << endl;
    }

    cout << "\n=== Exhaustive General Digraphs n=3,4 ===" << endl;
    for (int n = 3; n <= 4; n++) {
        int m = n * (n - 1);
        vector<pair<int,int>> arcs;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (i != j) arcs.push_back({i, j});
        double max_ea = -1e9, max_ek = -1e9;
        int pos_a = 0, pos_k = 0;
        for (uint32_t mask = 0; mask < (1u << m); mask++) {
            Digraph D(n);
            for (int e = 0; e < m; e++)
                if ((mask >> e) & 1) D.add_arc(arcs[e].first, arcs[e].second);
            bool ok = true;
            for (int i = 0; i < n; i++) if (D.out[i] == 0) { ok = false; break; }
            if (!ok) continue;
            auto ac = get_acyclic_sets(D);
            auto [ea, fa] = solve_exp_lp(D, ac);
            if (ea > max_ea) max_ea = ea;
            if (ea > 1e-7) {
                pos_a++;
                auto kp = get_kp_sets(D);
                auto [ek, fk] = solve_exp_lp(D, kp);
                if (ek > max_ek) max_ek = ek;
                if (ek > 1e-7) pos_k++;
            }
        }
        cout << "General digraphs n=" << n << ": max eps_acyc=" << max_ea << " (pos=" << pos_a
             << "), max eps_kp=" << max_ek << " (pos=" << pos_k << ")" << endl;
    }

    cout << "\n=== Random General & Oriented Digraphs n=5..8 ===" << endl;
    mt19937 rng(42);
    for (int n = 5; n <= 8; n++) {
        double max_ea = -1e9, max_ek = -1e9;
        int pos_a = 0, pos_k = 0;
        int trials = (n <= 6) ? 5000 : 1000;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            double p = 0.3 + 0.5 * (t % 10) / 10.0;
            bool allow_2cyc = (t % 2 == 0);
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    if (allow_2cyc) {
                        if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(i, j);
                        if (uniform_real_distribution<double>(0,1)(rng) < p) D.add_arc(j, i);
                    } else {
                        if (uniform_real_distribution<double>(0,1)(rng) < p) {
                            if (rng() & 1) D.add_arc(i, j);
                            else D.add_arc(j, i);
                        }
                    }
                }
            }
            bool ok = true;
            for (int i = 0; i < n; i++) if (D.out[i] == 0) { ok = false; break; }
            if (!ok) continue;
            auto ac = get_acyclic_sets(D);
            auto [ea, fa] = solve_exp_lp(D, ac);
            if (ea > max_ea) max_ea = ea;
            if (ea > 1e-7) {
                pos_a++;
                auto kp = get_kp_sets(D);
                auto [ek, fk] = solve_exp_lp(D, kp);
                if (ek > max_ek) max_ek = ek;
                if (ek > 1e-7) pos_k++;
            }
        }
        cout << "Random n=" << n << " (" << trials << " trials): max eps_acyc=" << max_ea
             << " (pos=" << pos_a << "), max eps_kp=" << max_ek << " (pos=" << pos_k << ")" << endl;
    }

    return 0;
}
