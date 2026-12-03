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
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    uint32_t out_nb(uint32_t S) const {
        uint32_t res = 0, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); res |= out[u]; tmp &= tmp - 1; }
        return res;
    }
};

bool has_1kernel_impl(const Digraph& D, uint32_t avail, uint32_t uncov) {
    if (uncov == 0) return true;
    int best_cnt = 1e9;
    uint32_t best_cands = 0, tmp = uncov;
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

// For larger n (up to 25), we use a cutting-plane oracle:
// Given weights f, find an acyclic set S (or bipartite set S) minimizing f(B(S)) - f(S).
// First, greedy/branch-and-bound for max weight acyclic set or min (f(B(S))-f(S)) over acyclic sets!
// Even simpler: for n <= 16, exact DP over all subsets.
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
            if ((D.in[u] & S) == 0 && ac[S ^ (1u << u)]) { ok = true; break; }
            tmp &= tmp - 1;
        }
        if (ok) { ac[S] = 1; res.push_back(S); }
    }
    return res;
}

pair<double, vector<double>> solve_exp_lp(const Digraph& D, const vector<uint32_t>& F) {
    int n = D.n;
    vector<uint32_t> active;
    vector<uint8_t> in_active(F.size(), 0);
    for (size_t i = 0; i < F.size(); i++) {
        if (__builtin_popcount(F[i]) == 1) { active.push_back(F[i]); in_active[i] = 1; }
    }
    vector<double> f(n, 1.0 / n);
    double eps = -1.0;
    for (int iter = 0; iter < 500; iter++) {
        int m = 2 + (int)active.size();
        vector<vector<double>> A(m, vector<double>(n + 1, 0.0));
        vector<double> b(m, 0.0), c(n + 1, 0.0);
        c[n] = 1.0;
        for (int j = 0; j < n; j++) { A[0][j] = 1.0; A[1][j] = -1.0; }
        b[0] = 1.0; b[1] = -1.0;
        for (size_t idx = 0; idx < active.size(); idx++) {
            uint32_t S = active[idx], B = D.out_nb(S) & ~S;
            for (int v = 0; v < n; v++) {
                if ((S >> v) & 1) A[2 + idx][v] = 1.0;
                else if ((B >> v) & 1) A[2 + idx][v] = -1.0;
            }
            A[2 + idx][n] = 1.0; b[2 + idx] = 1.0;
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
            uint32_t S = F[i], B = D.out_nb(S) & ~S;
            double diff = 0.0;
            uint32_t tmp = B; while (tmp) { diff += f[__builtin_ctz(tmp)]; tmp &= tmp - 1; }
            tmp = S; while (tmp) { diff -= f[__builtin_ctz(tmp)]; tmp &= tmp - 1; }
            if (diff < worst - 1e-9) { worst = diff; worst_i = (int)i; }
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

// Check if digraph has any directed 3-cycle
bool has_dir_c3(const Digraph& D) {
    for (int u = 0; u < D.n; u++)
        for (int v = 0; v < D.n; v++)
            if ((D.out[u] >> v) & 1)
                if (D.out[v] & D.in[u]) return true;
    return false;
}

int main() {
    cout << fixed << setprecision(6);

    // 1. Paley_7 minus 1 arc
    {
        Digraph P7 = paley(7);
        P7.del_arc(0, 1);
        auto kp = get_kp_sets(P7);
        auto [ek, fk] = solve_exp_lp(P7, kp);
        cout << "Paley_7 - 1 arc: |KP|=" << kp.size() << " eps_kp=" << ek << endl;
    }

    // 2. Check all 1-arc deletions from Paley_11 and 2-arc deletions
    {
        Digraph P11 = paley(11);
        P11.del_arc(0, 1);
        auto kp = get_kp_sets(P11);
        auto [ek, fk] = solve_exp_lp(P11, kp);
        cout << "Paley_11 - 1 arc: |KP|=" << kp.size() << " eps_kp=" << ek << endl;
    }

    // 3. Check ALL 2-regular / 3-regular / 4-regular directed-triangle-free circulants up to n=15
    cout << "\n=== Directed-triangle-free circulants n=7..15 ===" << endl;
    double best_dtf = -1e9;
    string best_dtf_name;
    for (int n = 7; n <= 15; n++) {
        int half = (n - 1) / 2;
        // Enumerate all oriented circulant subsets S of {1..n-1} with S cap (-S) = empty
        for (uint32_t mask = 1; mask < (1u << half); mask++) {
            // Try all sign patterns? For small popcount <= 4
            int k = __builtin_popcount(mask);
            if (k < 2 || k > 4) continue;
            vector<int> base;
            for (int i = 0; i < half; i++) if ((mask >> i) & 1) base.push_back(i + 1);
            for (uint32_t sgn = 0; sgn < (1u << (k - 1)); sgn++) {
                vector<int> S;
                for (int i = 0; i < k; i++) {
                    int d = base[i];
                    if (i > 0 && ((sgn >> (i - 1)) & 1)) d = n - d;
                    S.push_back(d);
                }
                Digraph D(n);
                for (int i = 0; i < n; i++) for (int s : S) D.add_arc(i, (i + s) % n);
                if (has_dir_c3(D)) continue;
                // Vertex-transitive! eps_kp = min_{S in KP} (|N^+[S]| - 2|S|) / n !
                // Fast check using get_acyclic_sets first (upper bound on eps_kp)
                auto ac = get_acyclic_sets(D);
                int min_diff = 1e9;
                for (uint32_t A : ac) {
                    int diff = __builtin_popcount(D.out_nb(A) | A) - 2 * __builtin_popcount(A);
                    if (diff < min_diff) min_diff = diff;
                }
                double ea = (double)min_diff / n;
                if (ea > best_dtf) {
                    best_dtf = ea;
                    stringstream ss;
                    ss << "C" << n << "(";
                    for (int i = 0; i < k; i++) ss << (i ? "," : "") << S[i];
                    ss << ")";
                    best_dtf_name = ss.str();
                }
                if (ea > -1e-9) {
                    auto kp = get_kp_sets(D);
                    int min_kp = 1e9;
                    for (uint32_t A : kp) {
                        int diff = __builtin_popcount(D.out_nb(A) | A) - 2 * __builtin_popcount(A);
                        if (diff < min_kp) min_kp = diff;
                    }
                    cout << "  DTF C" << n << " eps_acyc=" << ea << " eps_kp=" << (double)min_kp / n << endl;
                }
            }
        }
    }
    cout << "Best directed-triangle-free circulant (n<=15): " << best_dtf_name << " eps_acyc=" << best_dtf << endl;

    // 4. Test random non-tournament oriented graphs on n=8..12 for KP-Exp feasibility
    cout << "\n=== Searching for smallest non-tournament KP-Exp feasible digraph (n=8..11) ===" << endl;
    mt19937 rng(123);
    for (int n = 8; n <= 11; n++) {
        int found = 0;
        int min_edges = 1e9;
        double best_ek = -1e9;
        int trials = (n <= 9) ? 4000 : 1000;
        for (int t = 0; t < trials; t++) {
            Digraph D(n);
            double p = 0.6 + 0.35 * (t % 8) / 8.0;
            int m_edges = 0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (uniform_real_distribution<double>(0,1)(rng) < p) {
                        m_edges++;
                        if (rng() & 1) D.add_arc(i, j);
                        else D.add_arc(j, i);
                    }
            if (m_edges == n * (n - 1) / 2) continue; // skip tournaments
            bool ok = true;
            for (int i = 0; i < n; i++) if (__builtin_popcount(D.out[i]) < 2) { ok = false; break; }
            if (!ok) continue;
            auto ac = get_acyclic_sets(D);
            auto [ea, fa] = solve_exp_lp(D, ac);
            if (ea > 1e-7) {
                auto kp = get_kp_sets(D);
                auto [ek, fk] = solve_exp_lp(D, kp);
                if (ek > best_ek) best_ek = ek;
                if (ek > 1e-7) {
                    found++;
                    if (m_edges < min_edges) min_edges = m_edges;
                }
            }
        }
        cout << "Non-tournament n=" << n << ": found=" << found
             << " best_eps_kp=" << best_ek << " min_edges=" << (found ? min_edges : -1)
             << " (complete=" << n*(n-1)/2 << ")" << endl;
    }

    return 0;
}
