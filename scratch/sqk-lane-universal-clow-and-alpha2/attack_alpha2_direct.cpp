#include <bits/stdc++.h>
using namespace std;

// Exact LP solver (Simplex) for Plain WLQK and Sim(D) on small alpha(D)<=2 digraphs!
// Actually: use double Simplex (2-phase / dual simplex) OR projected subgradient + exact LP check.
// Here we write a clean, fast Revised/Tableau Simplex for small LPs (n <= 14, m <= 80).

struct Simplex {
    // Maximize c^T x subject to A x <= b, x >= 0
    // Returns {opt, primal x, dual y}
    static tuple<double, vector<double>, vector<double>> solve(
        const vector<vector<double>>& A, const vector<double>& b, const vector<double>& c) {
        int m = (int)A.size(), n = (int)c.size();
        vector<vector<double>> T(m + 2, vector<double>(n + 2, 0.0));
        vector<int> B(m), N(n + 1);
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n; ++j) T[i][j] = A[i][j];
            T[i][n] = -1.0;
            T[i][n + 1] = b[i];
            B[i] = n + i;
        }
        for (int j = 0; j < n; ++j) { T[m][j] = -c[j]; N[j] = j; }
        N[n] = -1;
        T[m + 1][n] = 1.0;

        auto pivot = [&](int r, int s) {
            double inv = 1.0 / T[r][s];
            for (int i = 0; i < m + 2; ++i) if (i != r) {
                double f = T[i][s] * inv;
                if (fabs(f) > 1e-15) {
                    for (int j = 0; j < n + 2; ++j) if (j != s) T[i][j] -= f * T[r][j];
                }
            }
            for (int j = 0; j < n + 2; ++j) if (j != s) T[r][j] *= inv;
            for (int i = 0; i < m + 2; ++i) if (i != r) T[i][s] *= -inv;
            T[r][s] = inv;
            swap(B[r], N[s]);
        };

        auto simplex = [&](int phase) -> bool {
            int x = (phase == 1) ? m + 1 : m;
            while (true) {
                int s = -1;
                for (int j = 0; j <= n; ++j) {
                    if (phase == 2 && N[j] == -1) continue;
                    if (s == -1 || T[x][j] < T[x][s] - 1e-12 || (fabs(T[x][j] - T[x][s]) <= 1e-12 && N[j] < N[s]))
                        s = j;
                }
                if (s == -1) return true;
                if (T[x][s] > -1e-11) return true;
                int r = -1;
                for (int i = 0; i < m; ++i) {
                    if (T[i][s] > 1e-11) {
                        if (r == -1 || T[i][n + 1] / T[i][s] < T[r][n + 1] / T[r][s] - 1e-12 ||
                            (fabs(T[i][n + 1] / T[i][s] - T[r][n + 1] / T[r][s]) <= 1e-12 && B[i] < B[r]))
                            r = i;
                    }
                }
                if (r == -1) return false;
                pivot(r, s);
            }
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
            for (int j = i + 1; j < n; ++j)
                if (!adj(i, j))
                    for (int k = j + 1; k < n; ++k)
                        if (!adj(i, k) && !adj(j, k)) return false;
        return true;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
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
            for (int j = i + 1; j < n; ++j)
                if (!adj(i, j)) {
                    uint32_t m = (1U << i) | (1U << j);
                    if (Npp(m) == all) qks.push_back(m);
                }
        return qks;
    }
};

// Solve exact Plain WLQK LP on a subset of QKs:
// Primal: min sum y_Q s.t. sum_Q y_Q * 1[v in N^+[Q]] >= 1 for all v. Then WLQK = 1 / opt!
// Actually: maximize t s.t. sum_v w_v = 1 (dual):
// Use: minimize sum_Q y_Q s.t. A y >= 1, y >= 0 => dual is max sum_v z_v s.t. A^T z <= 1, z >= 0!
// Then w* = z / (sum z), and WLQK = 1 / (sum z)!
pair<double, vector<double>> exact_wlqk(const Digraph& D, const vector<uint32_t>& qks) {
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
    if (opt <= 1e-9) return {1.0, vector<double>(n, 1.0 / n)};
    vector<double> w(n);
    for (int v = 0; v < n; ++v) w[v] = z[v] / opt;
    return {1.0 / opt, w};
}

// Solve exact Sim(D) LP: maximize t s.t.
// sum_Q lam_Q = 1, lam >= 0
// sum_Q lam_Q * 1[v in N^+[Q]] >= t
// sum_Q lam_Q * 1[v in Q] <= 1 - t   (so Sim(D) holds iff t >= 1/2!)
double exact_sim(const Digraph& D, const vector<uint32_t>& qks) {
    int n = D.n, m = (int)qks.size();
    if (m == 0) return 0.0;
    // Variables: lam_0..lam_{m-1}, t (m+1 vars)
    // Constraints:
    //   sum lam_j <= 1
    //   -sum lam_j <= -1
    //   t - sum_{j: v in N^+[Q_j]} lam_j <= 0   (n constraints)
    //   t + sum_{j: v in Q_j} lam_j <= 1        (n constraints)
    int rows = 2 + 2 * n, cols = m + 1;
    vector<vector<double>> A(rows, vector<double>(cols, 0.0));
    vector<double> b(rows, 0.0), c(cols, 0.0);
    c[m] = 1.0;
    for (int j = 0; j < m; ++j) { A[0][j] = 1.0; A[1][j] = -1.0; }
    b[0] = 1.0; b[1] = -1.0;
    for (int v = 0; v < n; ++v) {
        A[2 + v][m] = 1.0;
        b[2 + v] = 0.0;
        A[2 + n + v][m] = 1.0;
        b[2 + n + v] = 1.0;
        for (int j = 0; j < m; ++j) {
            if ((D.Np(qks[j]) >> v) & 1U) A[2 + v][j] = -1.0;
            if ((qks[j] >> v) & 1U) A[2 + n + v][j] = 1.0;
        }
    }
    auto [opt, x, y] = Simplex::solve(A, b, c);
    return opt;
}

// Filter QKs to Kings + Mutual-M-Kings
vector<uint32_t> mutual_mking_qks(const Digraph& D, const vector<uint32_t>& qks) {
    uint32_t all = (1U << D.n) - 1;
    auto is_king_in = [&](int x, uint32_t S) {
        uint32_t r1 = (1U << x) | (D.out[x] & S);
        uint32_t r2 = r1, t = r1;
        while (t) { int a = __builtin_ctz(t); t &= t - 1; r2 |= (D.out[a] & S); }
        return (r2 & S) == S;
    };
    vector<uint32_t> res;
    for (uint32_t Q : qks) {
        if (__builtin_popcount(Q) == 1) { res.push_back(Q); continue; }
        int u = __builtin_ctz(Q), v = __builtin_ctz(Q ^ (1U << u));
        uint32_t Mu = all & ~(D.out[u] | D.in[u] | (1U << u));
        uint32_t Mv = all & ~(D.out[v] | D.in[v] | (1U << v));
        if (is_king_in(v, Mu) && is_king_in(u, Mv)) res.push_back(Q);
    }
    return res;
}

// Generate random general alpha<=2 digraph (including C5-bar blowups!)
Digraph rand_c5_blowup(int n, bool oriented, mt19937_64& rng) {
    // 5 parts around C5 complement (non-edges only between adjacent parts i and i+1 mod 5!)
    // Wait: complement of C5 is C5, so edges between i and i+2, i+3 mod 5; cliques inside each part;
    // non-edges allowed between i and i+1 mod 5 (triangle-free complement => alpha <= 2!)
    Digraph D(n);
    vector<int> part(n);
    for (int i = 0; i < n; ++i) part[i] = i % 5;
    auto add_pair = [&](int u, int v) {
        if (oriented) { if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u); }
        else {
            int r = rng() % 3;
            if (r == 0) D.add_arc(u, v);
            else if (r == 1) D.add_arc(v, u);
            else { D.add_arc(u, v); D.add_arc(v, u); }
        }
    };
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int diff = (part[j] - part[i] + 5) % 5;
            if (diff == 0 || diff == 2 || diff == 3) {
                add_pair(i, j);
            } else {
                if (rng() % 3 == 0) add_pair(i, j);
            }
        }
    }
    return D;
}

int main() {
    mt19937_64 rng(999);
    cout << "=== Stress-testing Mutual-M-King WLQK, Full WLQK, and Sim(D) on alpha<=2 ===" << endl;
    double min_full = 1.0, min_mut = 1.0, min_sim = 1.0;
    int tested = 0, mut_fail = 0, sim_fail = 0, full_fail = 0;
    Digraph worst_mut_D;
    double worst_mut_val = 1.0;

    // 1. Random C5-blowups + co-bipartite
    for (int trial = 0; trial < 1500; ++trial) {
        int n = 6 + (trial % 6); // 6..11
        bool ori = (trial % 2 == 0);
        Digraph D = rand_c5_blowup(n, ori, rng);
        auto qks = D.all_qks();
        auto [vf, wf] = exact_wlqk(D, qks);
        auto mqks = mutual_mking_qks(D, qks);
        auto [vm, wm] = exact_wlqk(D, mqks);
        min_full = min(min_full, vf);
        min_mut = min(min_mut, vm);
        if (vf < 0.5 - 1e-7) full_fail++;
        if (vm < 0.5 - 1e-7) {
            mut_fail++;
            if (vm < worst_mut_val) { worst_mut_val = vm; worst_mut_D = D; }
        }
        if (D.is_source_free()) {
            double vs = exact_sim(D, qks);
            min_sim = min(min_sim, vs);
            if (vs < 0.5 - 1e-7) sim_fail++;
        }
        tested++;
    }
    cout << "C5-blowups (n=6..11, " << tested << " graphs): min_full=" << min_full
         << " min_mut=" << min_mut << " (mut_fails=" << mut_fail << ") min_sim=" << min_sim
         << " (sim_fails=" << sim_fail << ")" << endl;

    // 2. SA minimizing Mutual-M-King WLQK on general alpha<=2 (n=7..11)
    for (int n : {7, 8, 9, 10}) {
        double best_v = 1.0;
        Digraph best_D(n);
        for (int rep = 0; rep < 15; ++rep) {
            Digraph D = rand_c5_blowup(n, true, rng);
            auto qks = D.all_qks();
            double cur = exact_wlqk(D, mutual_mking_qks(D, qks)).first;
            double temp = 0.05;
            for (int st = 0; st < 800; ++st) {
                if (cur < best_v) { best_v = cur; best_D = D; }
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                int mv = rng() % 3; // 0: u->v, 1: v->u, 2: non-edge
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (mv == 0) D.add_arc(u, v);
                else if (mv == 1) D.add_arc(v, u);
                if (!D.is_alpha2()) {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (huv) D.add_arc(u, v);
                    if (hvu) D.add_arc(v, u);
                    continue;
                }
                auto nqks = D.all_qks();
                double nxt = exact_wlqk(D, mutual_mking_qks(D, nqks)).first;
                if (nxt <= cur || exp(-(nxt - cur) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    cur = nxt;
                } else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (huv) D.add_arc(u, v);
                    if (hvu) D.add_arc(v, u);
                }
                temp *= 0.995;
            }
        }
        auto qks = best_D.all_qks();
        double vf = exact_wlqk(best_D, qks).first;
        cout << "SA Mutual-M-King (ori, n=" << n << "): min_mut=" << best_v << " (full_WLQK=" << vf << ")" << endl;
    }

    // 3. SA minimizing Full Plain WLQK and Sim(D) on source-free alpha<=2 (n=7..10)
    for (int n : {7, 8, 9, 10}) {
        double best_s = 1.0, best_w = 1.0;
        for (int rep = 0; rep < 12; ++rep) {
            Digraph D = rand_c5_blowup(n, true, rng);
            if (!D.is_source_free()) continue;
            auto qks = D.all_qks();
            double cur = exact_sim(D, qks);
            double temp = 0.05;
            for (int st = 0; st < 600; ++st) {
                if (cur < best_s) {
                    best_s = cur;
                    best_w = min(best_w, exact_wlqk(D, D.all_qks()).first);
                }
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool huv = D.has_arc(u, v), hvu = D.has_arc(v, u);
                int mv = rng() % 3;
                D.rem_arc(u, v); D.rem_arc(v, u);
                if (mv == 0) D.add_arc(u, v);
                else if (mv == 1) D.add_arc(v, u);
                if (!D.is_alpha2() || !D.is_source_free()) {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (huv) D.add_arc(u, v);
                    if (hvu) D.add_arc(v, u);
                    continue;
                }
                double nxt = exact_sim(D, D.all_qks());
                if (nxt <= cur || exp(-(nxt - cur) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    cur = nxt;
                } else {
                    D.rem_arc(u, v); D.rem_arc(v, u);
                    if (huv) D.add_arc(u, v);
                    if (hvu) D.add_arc(v, u);
                }
                temp *= 0.995;
            }
        }
        cout << "SA Sim(D) (ori sf alpha<=2, n=" << n << "): min_sim=" << best_s << " min_wlqk=" << best_w << endl;
    }
    return 0;
}
