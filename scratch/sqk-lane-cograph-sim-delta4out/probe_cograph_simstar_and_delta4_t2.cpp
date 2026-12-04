#include <bits/stdc++.h>
using namespace std;

struct Simplex {
    int m, n;
    vector<vector<double>> T;
    vector<int> B, N;
    const double EPS = 1e-9;
    Simplex(const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c) {
        m = (int)b.size(); n = (int)c.size();
        N.resize(n + 1); B.resize(m);
        T.assign(m + 2, vector<double>(n + 2, 0.0));
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < n; j++) T[i][j] = A[i][j];
            T[i][n] = -1.0; T[i][n + 1] = b[i]; B[i] = n + i;
        }
        for (int j = 0; j < n; j++) { T[m][j] = -c[j]; N[j] = j; }
        N[n] = -1; T[m + 1][n] = 1.0;
    }
    void pivot(int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i < m + 2; i++) if (i != r) {
            if (fabs(T[i][s]) > EPS) {
                double f = T[i][s] * inv;
                for (int j = 0; j < n + 2; j++) if (j != s) T[i][j] -= f * T[r][j];
                T[i][s] = -f;
            }
        }
        for (int j = 0; j < n + 2; j++) if (j != s) T[r][j] *= inv;
        T[r][s] = inv; swap(B[r], N[s]);
    }
    bool simplex(int phase) {
        int x = (phase == 1 ? m + 1 : m);
        while (true) {
            int s = -1;
            for (int j = 0; j <= n; j++) {
                if (phase == 2 && N[j] == -1) continue;
                if (s == -1 || T[x][j] < T[x][s] - EPS || (fabs(T[x][j] - T[x][s]) <= EPS && N[j] < N[s])) s = j;
            }
            if (T[x][s] >= -EPS) return true;
            int r = -1;
            for (int i = 0; i < m; i++) {
                if (T[i][s] <= EPS) continue;
                if (r == -1 || T[i][n + 1] / T[i][s] < T[r][n + 1] / T[r][s] - EPS ||
                    (fabs(T[i][n + 1] / T[i][s] - T[r][n + 1] / T[r][s]) <= EPS && B[i] < B[r])) r = i;
            }
            if (r == -1) return false;
            pivot(r, s);
        }
    }
    pair<bool, double> solve() {
        int r = 0;
        for (int i = 1; i < m; i++) if (T[i][n + 1] < T[r][n + 1]) r = i;
        if (T[r][n + 1] < -EPS) {
            pivot(r, n);
            if (!simplex(1) || T[m + 1][n + 1] < -EPS) return {false, -1e9};
            for (int i = 0; i < m; i++) if (B[i] == -1) {
                int s = -1;
                for (int j = 0; j <= n; j++)
                    if (s == -1 || T[i][j] < T[i][s] - EPS || (fabs(T[i][j] - T[i][s]) <= EPS && N[j] < N[s])) s = j;
                pivot(i, s);
            }
        }
        if (!simplex(2)) return {false, 1e9};
        return {true, T[m][n + 1]};
    }
};

struct Digraph32 { int n; vector<uint32_t> out; };

int count_sources(const Digraph32& D) {
    uint32_t has_in = 0;
    for (int i = 0; i < D.n; i++) has_in |= D.out[i];
    return D.n - __builtin_popcount(has_in);
}

vector<uint32_t> get_qks(const Digraph32& D) {
    int n = D.n; uint32_t full = (1u << n) - 1u;
    vector<uint32_t> adj(n, 0);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (((D.out[i] >> j) & 1u) || ((D.out[j] >> i) & 1u)) adj[i] |= (1u << j);
    vector<uint32_t> qks;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb, uint32_t n1) {
        if (idx == n) {
            if (!cur) return;
            uint32_t n2 = n1, tmp = n1;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[u]; }
            if (n2 == full) qks.push_back(cur);
            return;
        }
        dfs(idx + 1, cur, forb, n1);
        if (!((forb >> idx) & 1u))
            dfs(idx + 1, cur | (1u << idx), forb | adj[idx] | (1u << idx), n1 | (1u << idx) | D.out[idx]);
    };
    dfs(0, 0, 0, 0);
    return qks;
}

double solve_simstar(const Digraph32& D) {
    auto qks = get_qks(D);
    int m = (int)qks.size(), n = D.n, s = count_sources(D);
    if (m == 0) return -1.0;
    vector<vector<double>> A(n + 3, vector<double>(m + 1, 0.0));
    vector<double> b(n + 3, 0.0), c(m + 1, 0.0);
    c[m] = 1.0;
    for (int j = 0; j < m; j++) {
        A[0][j] = 1.0; A[1][j] = -1.0;
        A[2][j] = (double)__builtin_popcount(qks[j]);
    }
    b[0] = 1.0; b[1] = -1.0; b[2] = 0.5 * (n + s);
    for (int v = 0; v < n; v++) {
        A[3 + v][m] = 1.0;
        for (int j = 0; j < m; j++) {
            uint32_t q = qks[j], n1 = q, tmp = q;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[u]; }
            if ((n1 >> v) & 1u) A[3 + v][j] = -1.0;
        }
    }
    Simplex lp(A, b, c);
    auto [ok, val] = lp.solve();
    return ok ? val : -1.0;
}

vector<uint32_t> gen_cograph_undir(int n, mt19937& rng, int depth = 0) {
    vector<uint32_t> adj(n, 0);
    if (n <= 1) return adj;
    int k = 2 + (rng() % min(3, n - 1));
    vector<int> sizes(k, 1);
    for (int i = 0; i < n - k; i++) sizes[rng() % k]++;
    bool is_join = (depth == 0) ? true : (rng() % 2 == 0);
    int off = 0;
    for (int p = 0; p < k; p++) {
        auto sub = gen_cograph_undir(sizes[p], rng, depth + 1);
        for (int i = 0; i < sizes[p]; i++) adj[off + i] |= (sub[i] << off);
        if (is_join) {
            uint32_t mp = ((1u << sizes[p]) - 1u) << off;
            uint32_t mo = ((1u << n) - 1u) ^ mp;
            for (int i = 0; i < sizes[p]; i++) adj[off + i] |= mo;
        }
        off += sizes[p];
    }
    return adj;
}

struct Digraph64 {
    int n; vector<uint64_t> out, in;
    Digraph64(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    bool ok(bool ori) const {
        for (int i = 0; i < n; i++) {
            if (!in[i] || !out[i] || __builtin_popcountll(out[i]) > 4) return false;
            if (ori && (out[i] & in[i])) return false;
        }
        return true;
    }
};

int eval_t2_best(const Digraph64& D) {
    int n = D.n, best = -1e9;
    for (int v = 0; v < n; v++) {
        uint64_t np = (1ULL << v) | D.out[v], S = 0;
        for (int u = 0; u < n; u++) if (!((np >> u) & 1ULL) && (D.in[u] & ~np) == 0) S |= (1ULL << u);
        uint64_t nps = 0, tmp = S;
        while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
        int a = ((nps >> v) & 1ULL) ? 0 : 1;
        best = max(best, __builtin_popcountll(np | S | nps) - 2 * (__builtin_popcountll(S) + a));
    }
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
        bool uv = (D.out[u] >> v) & 1ULL, vu = (D.out[v] >> u) & 1ULL;
        uint64_t np = (1ULL << u) | (1ULL << v) | D.out[u] | D.out[v], S = 0;
        for (int w = 0; w < n; w++) if (!((np >> w) & 1ULL) && (D.in[w] & ~np) == 0) S |= (1ULL << w);
        uint64_t nps = 0, tmp = S;
        while (tmp) { int s = __builtin_ctzll(tmp); tmp &= tmp - 1; nps |= D.out[s]; }
        int sc = __builtin_popcountll(S), uc = __builtin_popcountll(np | S | nps);
        int a = (!uv && !vu) ? ((((nps >> u) & 1ULL) ? 0 : 1) + (((nps >> v) & 1ULL) ? 0 : 1))
                             : ((((nps >> u) & 1ULL) && ((nps >> v) & 1ULL)) ? 0 : 1);
        best = max(best, uc - 2 * (sc + a));
    }
    return best;
}

int main() {
    mt19937 rng(1337);
    for (int dig : {0, 1}) {
        int tested = 0, fails = 0;
        double min_t = 1e9;
        for (int n = 2; n <= 11; n++) {
            int trials = (n <= 8 ? 600 : 250);
            for (int tr = 0; tr < trials; tr++) {
                auto u = gen_cograph_undir(n, rng);
                Digraph32 D{n, vector<uint32_t>(n, 0)};
                for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if ((u[i] >> j) & 1u) {
                    if (dig && rng() % 5 == 0) { D.out[i] |= (1u << j); D.out[j] |= (1u << i); }
                    else if (rng() % 2) D.out[i] |= (1u << j);
                    else D.out[j] |= (1u << i);
                }
                tested++;
                double t = solve_simstar(D);
                if (t < min_t) min_t = t;
                if (t < 0.5 - 1e-6) {
                    fails++;
                    if (fails <= 3) cout << "Sim* FAIL dig=" << dig << " n=" << n << " s=" << count_sources(D) << " t=" << t << "\n";
                }
            }
        }
        cout << "Cograph Sim*(D) [incl. sources] (dig=" << dig << "): tested=" << tested
             << " fails=" << fails << " min_t=" << fixed << setprecision(6) << min_t << "\n";
    }

    for (int k : {3, 4}) {
        int r = 2, m = 2, n = k * r * (1 + m);
        Digraph64 seed(n);
        auto core = [&](int i, int a) { return i * r + a; };
        auto leaf = [&](int i, int a, int l) { return k * r + (i * r + a) * m + l; };
        for (int i = 0; i < k; i++) {
            int ni = (i + 1) % k;
            for (int a = 0; a < r; a++) {
                for (int b = 0; b < r; b++) seed.add_arc(core(i, a), core(ni, b));
                for (int l = 0; l < m; l++) {
                    seed.add_arc(core(i, a), leaf(i, a, l));
                    seed.add_arc(leaf(i, a, l), core(i, (a + 1) % r));
                }
            }
        }
        for (int ori : {1, 0}) {
            int best_min = eval_t2_best(seed);
            for (int re = 0; re < 8; re++) {
                Digraph64 D = seed;
                int cur = eval_t2_best(D);
                for (int st = 0; st < 2000; st++) {
                    double temp = 1.5 * pow(0.05, (double)st / 2000);
                    int u = rng() % n, du = __builtin_popcountll(D.out[u]);
                    int op = rng() % 3;
                    Digraph64 D2 = D;
                    if (op == 0 && du >= 1) {
                        vector<int> outs; for (int j = 0; j < n; j++) if ((D.out[u] >> j) & 1ULL) outs.push_back(j);
                        int v = outs[rng() % outs.size()], w = rng() % n;
                        if (w == u || w == v || ((D.out[u] >> w) & 1ULL)) continue;
                        if (ori && ((D.out[w] >> u) & 1ULL)) continue;
                        D2.out[u] ^= (1ULL << v) | (1ULL << w);
                        D2.in[v] ^= (1ULL << u); D2.in[w] |= (1ULL << u);
                    } else if (op == 1 && du < 4) {
                        int w = rng() % n;
                        if (w == u || ((D.out[u] >> w) & 1ULL)) continue;
                        if (ori && ((D.out[w] >> u) & 1ULL)) continue;
                        D2.add_arc(u, w);
                    } else if (op == 2 && du > 1) {
                        vector<int> outs; for (int j = 0; j < n; j++) if ((D.out[u] >> j) & 1ULL) outs.push_back(j);
                        int v = outs[rng() % outs.size()];
                        D2.out[u] ^= (1ULL << v); D2.in[v] ^= (1ULL << u);
                    } else continue;
                    if (!D2.ok(ori == 1)) continue;
                    int nxt = eval_t2_best(D2);
                    if (nxt <= cur || (double)(rng() % 10000) / 10000.0 < exp((cur - nxt) / temp)) {
                        D = D2; cur = nxt;
                        best_min = min(best_min, cur);
                    }
                }
            }
            cout << "Seeded SA C_" << k << "[I_2]+2partner (n=" << n << ", ori=" << ori
                 << "): min best_t2 = " << best_min << "\n";
        }
    }
    return 0;
}
