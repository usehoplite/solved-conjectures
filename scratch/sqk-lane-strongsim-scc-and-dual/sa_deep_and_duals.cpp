#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out;
    vector<uint32_t> in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q); q &= q - 1;
                uint32_t nxt = adj[u] & ~vis;
                vis |= nxt; q |= nxt;
            }
            return vis == ((1u << n) - 1u);
        };
        return bfs(out) && bfs(in);
    }
};

static vector<uint32_t> enumerate_qks(const Digraph& D, uint32_t allowed_mask, uint32_t req_mask, int limit = 4000) {
    int n = D.n;
    vector<uint32_t> res;
    vector<uint32_t> confl(n, 0);
    for (int i = 0; i < n; ++i) confl[i] = D.out[i] | D.in[i] | (1u << i);
    auto dfs = [&](auto&& self, uint32_t cur, uint32_t avail) -> void {
        if ((int)res.size() >= limit) return;
        if (avail == 0) {
            uint32_t n1 = cur, tmp = cur;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[u]; }
            uint32_t n2 = n1;
            tmp = n1 & allowed_mask;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= (D.out[u] & allowed_mask); }
            if ((n2 & req_mask) == req_mask) res.push_back(cur);
            return;
        }
        int u = __builtin_ctz(avail);
        uint32_t rest = avail & ~(1u << u);
        self(self, cur | (1u << u), rest & ~confl[u]);
        self(self, cur, rest);
    };
    dfs(dfs, 0u, allowed_mask);
    return res;
}

struct LPResult {
    double beta;
    vector<double> dual_y;
    vector<pair<int, double>> primal_x;
    vector<uint32_t> qks;
    bool ok;
};

static LPResult solve_game_lp(const vector<vector<double>>& rows) {
    int m = (int)rows.size();
    int k = m > 0 ? (int)rows[0].size() : 0;
    LPResult res;
    res.ok = false;
    res.beta = -1e9;
    if (m == 0 || k == 0) return res;

    int ncols = k + m;
    vector<vector<double>> T(m + 1, vector<double>(ncols + 1, 0.0));
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) T[i][j] = -(rows[i][j] + 1.0);
        T[i][k + i] = 1.0;
        T[i][ncols] = -1.0;
        basis[i] = k + i;
    }
    for (int j = 0; j < k; ++j) T[m][j] = 1.0;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int leave = -1;
        double min_rhs = -1e-9;
        for (int i = 0; i < m; ++i) {
            if (T[i][ncols] < min_rhs) { min_rhs = T[i][ncols]; leave = i; }
        }
        if (leave == -1) { res.ok = true; break; }
        int enter = -1;
        double best_ratio = 1e300;
        for (int j = 0; j < ncols; ++j) {
            if (T[leave][j] < -EPS) {
                double ratio = -T[m][j] / T[leave][j];
                if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && j < enter)) {
                    best_ratio = ratio; enter = j;
                }
            }
        }
        if (enter == -1) return res;
        double inv_piv = 1.0 / T[leave][enter];
        for (int j = 0; j <= ncols; ++j) T[leave][j] *= inv_piv;
        T[leave][enter] = 1.0;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double factor = T[i][enter];
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= ncols; ++j) T[i][j] -= factor * T[leave][j];
            T[i][enter] = 0.0;
        }
        basis[leave] = enter;
    }
    if (!res.ok) return res;
    double obj = -T[m][ncols];
    if (obj <= 1e-12) { res.ok = false; return res; }
    res.beta = 1.0 / obj - 1.0;
    res.dual_y.assign(m, 0.0);
    double sum_z = 0.0;
    for (int i = 0; i < m; ++i) {
        double zi = max(0.0, T[m][k + i]);
        res.dual_y[i] = zi; sum_z += zi;
    }
    if (sum_z > 1e-12) for (int i = 0; i < m; ++i) res.dual_y[i] /= sum_z;
    for (int i = 0; i < m; ++i) {
        if (basis[i] < k && T[i][ncols] > 1e-10) res.primal_x.push_back({basis[i], T[i][ncols] / obj});
    }
    return res;
}

static LPResult eval_strongsim(const Digraph& D, uint32_t allowed_mask, uint32_t req_mask) {
    vector<uint32_t> qks = enumerate_qks(D, allowed_mask, req_mask);
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((allowed_mask >> i) & 1u) verts.push_back(i);
    int nv = (int)verts.size();
    int k = (int)qks.size();
    if (k == 0 || nv == 0) return LPResult{-1e9, {}, {}, {}, false};
    vector<vector<double>> A(2 * nv, vector<double>(k, 0.0));
    for (int j = 0; j < k; ++j) {
        uint32_t Q = qks[j];
        uint32_t np = Q, tmp = Q;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; np |= (D.out[u] & allowed_mask); }
        for (int idx = 0; idx < nv; ++idx) {
            int v = verts[idx];
            A[idx][j] = ((np >> v) & 1u) ? 1.0 : 0.0;
            A[nv + idx][j] = ((Q >> v) & 1u) ? 0.0 : 1.0;
        }
    }
    auto r = solve_game_lp(A);
    r.qks = move(qks);
    return r;
}

static void print_extremal(const string& name, const Digraph& D, const LPResult& r) {
    printf("  [%s] n=%d |Q|=%zu beta_strong=%.6f\n", name.c_str(), D.n, r.qks.size(), r.beta);
    printf("    dual w: ");
    for (int i = 0; i < D.n; ++i) printf("%.3f ", r.dual_y[i]);
    printf("\n    dual c: ");
    for (int i = 0; i < D.n; ++i) printf("%.3f ", r.dual_y[D.n + i]);
    printf("\n    primal support (%zu QKs):", r.primal_x.size());
    for (auto [idx, prob] : r.primal_x) {
        printf(" (%.3f:{", prob);
        uint32_t Q = r.qks[idx];
        bool first = true;
        for (int v = 0; v < D.n; ++v) if ((Q >> v) & 1u) { if (!first) printf(","); printf("%d", v); first = false; }
        printf("})");
    }
    printf("\n");
}

static Digraph make_P7() {
    Digraph D(7);
    for (int i = 0; i < 7; ++i) {
        D.add_arc(i, (i + 1) % 7);
        D.add_arc(i, (i + 2) % 7);
        D.add_arc(i, (i + 4) % 7);
    }
    return D;
}

static Digraph make_P7_plus() {
    Digraph D(14);
    for (int i = 0; i < 7; ++i) {
        D.add_arc(i, (i + 1) % 7);
        D.add_arc(i, (i + 2) % 7);
        D.add_arc(i, (i + 4) % 7);
        D.add_arc(i, 7 + i);
    }
    return D;
}

static Digraph make_C4() {
    Digraph D(4);
    for (int i = 0; i < 4; ++i) D.add_arc(i, (i + 1) % 4);
    return D;
}

static Digraph gen_alpha2_sc(int n, bool allow_digons, mt19937& rng) {
    // Co-bipartite or general alpha <= 2: start from two cliques (or random edges with alpha <= 2)
    for (int attempt = 0; attempt < 200; ++attempt) {
        Digraph D(n);
        int s = n / 2;
        uniform_real_distribution<double> U(0.0, 1.0);
        double pd = allow_digons ? 0.2 : 0.0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                bool same = (i < s) == (j < s);
                bool present = same || (U(rng) < 0.45);
                if (!present) continue;
                if (U(rng) < pd) { D.add_arc(i, j); D.add_arc(j, i); }
                else if (rng() % 2) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
        if (D.is_strongly_connected()) return D;
    }
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    return D;
}

static Digraph gen_sc(int n, bool allow_digons, mt19937& rng) {
    for (int attempt = 0; attempt < 200; ++attempt) {
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        uniform_real_distribution<double> U(0.0, 1.0);
        double p = 0.1 + 0.5 * U(rng);
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                if (i == j || D.has_arc(i, j)) continue;
                if (!allow_digons && D.has_arc(j, i)) continue;
                if (U(rng) < p) D.add_arc(i, j);
            }
        }
        if (D.is_strongly_connected()) return D;
    }
    Digraph D(n);
    for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
    return D;
}

int main() {
    mt19937 rng(1222026);

    printf("=== Benchmark Extremals ===\n");
    {
        auto C4 = make_C4();
        auto r = eval_strongsim(C4, (1u << 4) - 1, (1u << 4) - 1);
        print_extremal("C4", C4, r);
        auto P7 = make_P7();
        auto r2 = eval_strongsim(P7, (1u << 7) - 1, (1u << 7) - 1);
        print_extremal("P7", P7, r2);
        auto P7p = make_P7_plus();
        auto r3 = eval_strongsim(P7p, (1u << 14) - 1, (1u << 14) - 1);
        print_extremal("P7+", P7p, r3);
    }

    // Deep SA on General Strongly Connected Cores (n = 6..11, oriented & digons)
    {
        int evals = 0, fails = 0;
        double min_b = 1e9;
        Digraph worst;
        LPResult worst_r;
        for (int n = 6; n <= 11; ++n) {
            int restarts = (n <= 9) ? 40 : 18;
            int steps = (n <= 9) ? 300 : 180;
            for (int rs = 0; rs < restarts; ++rs) {
                bool dig = (rs % 2 == 1);
                Digraph D = gen_sc(n, dig, rng);
                uint32_t all = (1u << n) - 1;
                auto r = eval_strongsim(D, all, all);
                if (!r.ok) continue;
                evals++;
                double cur = r.beta;
                if (cur < min_b) { min_b = cur; worst = D; worst_r = r; }
                if (cur < 0.5 - 1e-7) fails++;
                for (int st = 0; st < steps; ++st) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (D2.has_arc(u, v)) D2.del_arc(u, v);
                    else {
                        if (!dig && D2.has_arc(v, u)) D2.del_arc(v, u);
                        D2.add_arc(u, v);
                    }
                    if (!D2.is_strongly_connected()) continue;
                    auto r2 = eval_strongsim(D2, all, all);
                    if (!r2.ok) continue;
                    evals++;
                    if (r2.beta < min_b) { min_b = r2.beta; worst = D2; worst_r = r2; }
                    if (r2.beta < 0.5 - 1e-7) fails++;
                    double T = 0.025 * (1.0 - (double)st / steps) + 1e-4;
                    if (r2.beta <= cur || exp((cur - r2.beta) / T) > (double)rng() / rng.max()) {
                        D = D2; cur = r2.beta;
                    }
                }
            }
        }
        printf("\n[General SC StrongSim SA] evals=%d fails=%d min_beta=%.6f\n", evals, fails, min_b);
        print_extremal("Worst General SC", worst, worst_r);
    }

    // Deep SA on alpha <= 2 SC (co-bipartite, n=5..11)
    {
        int evals = 0, fails = 0;
        double min_b = 1e9;
        Digraph worst;
        LPResult worst_r;
        for (int n = 5; n <= 11; ++n) {
            int restarts = (n <= 9) ? 30 : 12;
            int steps = (n <= 9) ? 250 : 150;
            int s = n / 2;
            for (int rs = 0; rs < restarts; ++rs) {
                bool dig = (rs % 2 == 1);
                Digraph D = gen_alpha2_sc(n, dig, rng);
                uint32_t all = (1u << n) - 1;
                auto r = eval_strongsim(D, all, all);
                if (!r.ok) continue;
                evals++;
                double cur = r.beta;
                if (cur < min_b) { min_b = cur; worst = D; worst_r = r; }
                if (cur < 0.5 - 1e-7) fails++;
                for (int st = 0; st < steps; ++st) {
                    Digraph D2 = D;
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    bool same = (u < s) == (v < s);
                    if (same) {
                        // keep clique: flip arc or toggle digon
                        if (dig && (rng() % 3 == 0)) {
                            if (D2.has_arc(u, v) && D2.has_arc(v, u)) D2.del_arc(u, v);
                            else { D2.add_arc(u, v); D2.add_arc(v, u); }
                        } else {
                            D2.del_arc(u, v); D2.del_arc(v, u);
                            D2.add_arc(v, u);
                        }
                    } else {
                        if (D2.has_arc(u, v)) D2.del_arc(u, v);
                        else {
                            if (!dig && D2.has_arc(v, u)) D2.del_arc(v, u);
                            D2.add_arc(u, v);
                        }
                    }
                    if (!D2.is_strongly_connected()) continue;
                    auto r2 = eval_strongsim(D2, all, all);
                    if (!r2.ok) continue;
                    evals++;
                    if (r2.beta < min_b) { min_b = r2.beta; worst = D2; worst_r = r2; }
                    if (r2.beta < 0.5 - 1e-7) fails++;
                    double T = 0.025 * (1.0 - (double)st / steps) + 1e-4;
                    if (r2.beta <= cur || exp((cur - r2.beta) / T) > (double)rng() / rng.max()) {
                        D = D2; cur = r2.beta;
                    }
                }
            }
        }
        printf("\n[Co-Bipartite (alpha<=2) SC StrongSim SA] evals=%d fails=%d min_beta=%.6f\n", evals, fails, min_b);
        print_extremal("Worst Co-Bipartite SC", worst, worst_r);
    }

    return 0;
}
