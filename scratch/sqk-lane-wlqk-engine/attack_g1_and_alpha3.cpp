#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> adj, in_adj, undir, out2;
    Digraph(int n_ = 0) : n(n_), adj(n_, 0), in_adj(n_, 0), undir(n_, 0), out2(n_, 0) {}
    void compute_aux() {
        in_adj.assign(n, 0);
        undir.assign(n, 0);
        out2.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                in_adj[v] |= (1u << u);
                undir[u] |= (1u << v);
                undir[v] |= (1u << u);
                a &= a - 1;
            }
        }
        for (int u = 0; u < n; ++u) {
            uint32_t m = (1u << u) | adj[u];
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                m |= adj[v];
                a &= a - 1;
            }
            out2[u] = m;
        }
    }
    bool is_source_free() const {
        for (int u = 0; u < n; ++u) if (in_adj[u] == 0) return false;
        return true;
    }
    bool is_indom_free() const {
        for (int u = 0; u < n; ++u) {
            uint32_t a = adj[u];
            while (a) {
                int v = __builtin_ctz(a);
                if ((in_adj[u] & ~in_adj[v]) == 0) return false;
                a &= a - 1;
            }
        }
        return true;
    }
    int alpha() const {
        int best = 0;
        auto dfs = [&](auto&& self, int v, int sz, uint32_t forbid) -> void {
            if (sz > best) best = sz;
            if (sz + (n - v) <= best) return;
            if (v == n) return;
            if (!((forbid >> v) & 1u)) self(self, v + 1, sz + 1, forbid | undir[v] | (1u << v));
            self(self, v + 1, sz, forbid);
        };
        dfs(dfs, 0, 0, 0);
        return best;
    }
    vector<uint32_t> find_qks(int limit = 500) const {
        uint32_t full = (1u << n) - 1u;
        vector<uint32_t> qks;
        auto dfs = [&](auto&& self, int v, uint32_t mask, uint32_t forbid, uint32_t cov2) -> void {
            if ((int)qks.size() >= limit) return;
            if (v == n) {
                if (cov2 == full) qks.push_back(mask);
                return;
            }
            if (!((forbid >> v) & 1u))
                self(self, v + 1, mask | (1u << v), forbid | undir[v] | (1u << v), cov2 | out2[v]);
            self(self, v + 1, mask, forbid, cov2);
        };
        dfs(dfs, 0, 0, 0, 0);
        return qks;
    }
    uint32_t closed_out(uint32_t q) const {
        uint32_t res = q, m = q;
        while (m) {
            int u = __builtin_ctz(m);
            res |= adj[u];
            m &= m - 1;
        }
        return res;
    }
};

struct GameSol {
    double val;
    vector<double> x, y;
};

GameSol solve_game_simplex(const vector<vector<double>>& M) {
    int m = (int)M.size(), k = (int)M[0].size();
    double mn = M[0][0];
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < k; ++j)
            if (M[i][j] < mn) mn = M[i][j];
    double shift = (mn <= 0.0) ? (1.0 - mn) : 0.0;
    int ncols = k + m + 1;
    vector<vector<double>> T(m + 1, vector<double>(ncols, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) T[i][j] = M[i][j] + shift;
        T[i][k + i] = 1.0;
        T[i][k + m] = 1.0;
    }
    for (int j = 0; j < k; ++j) T[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = k + i;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 15000; ++iter) {
        int enter = -1;
        double best_rc = -EPS;
        for (int col = 0; col < k + m; ++col) {
            if (T[m][col] < best_rc) { best_rc = T[m][col]; enter = col; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_ratio = 1e100;
        for (int i = 0; i < m; ++i) {
            if (T[i][enter] > EPS) {
                double r = T[i][k + m] / T[i][enter];
                if (r < best_ratio - 1e-13 || (fabs(r - best_ratio) <= 1e-13 && basis[i] < basis[leave])) {
                    best_ratio = r; leave = i;
                }
            }
        }
        if (leave == -1) break;
        double piv = T[leave][enter];
        for (int col = 0; col < ncols; ++col) T[leave][col] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i != leave && fabs(T[i][enter]) > 1e-15) {
                double fac = T[i][enter];
                for (int col = 0; col < ncols; ++col) T[i][col] -= fac * T[leave][col];
            }
        }
        basis[leave] = enter;
    }
    double opt_z = T[m][k + m];
    double v_shifted = 1.0 / opt_z;
    GameSol sol;
    sol.val = v_shifted - shift;
    sol.y.assign(k, 0.0);
    for (int i = 0; i < m; ++i) if (basis[i] < k) sol.y[basis[i]] = max(0.0, T[i][k + m] * v_shifted);
    sol.x.assign(m, 0.0);
    for (int i = 0; i < m; ++i) sol.x[i] = max(0.0, T[m][k + i] * v_shifted);
    return sol;
}

double eval_g1_simplex(const Digraph& G, vector<uint32_t>& qks) {
    qks = G.find_qks(120);
    int m = (int)qks.size();
    if (m == 0 || m >= 120) return 1.0;
    vector<uint32_t> covs(m);
    for (int i = 0; i < m; ++i) covs[i] = G.closed_out(qks[i]);
    vector<vector<double>> A(m, vector<double>(m, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            if (i == j) continue;
            int f12 = ((qks[j] & ~covs[i]) == 0) ? 1 : 0;
            int f21 = ((qks[i] & ~covs[j]) == 0) ? 1 : 0;
            A[i][j] = (double)(f12 - f21);
        }
    }
    auto sol = solve_game_simplex(A);
    double mc = 1.0;
    for (int v = 0; v < G.n; ++v) {
        double c = 0.0;
        for (int i = 0; i < m; ++i) if ((covs[i] >> v) & 1u) c += sol.x[i];
        mc = min(mc, c);
    }
    return mc;
}

void test_g1_exhaustive_n4_n5() {
    cout << "=== 1. Exhaustive G1 check on all n=4 digraphs (4096) and n=5 oriented (59049) ===\n";
    // n=4: 6 pairs, each has 4 states (00, 01, 10, 11) -> 4^6 = 4096
    vector<pair<int,int>> pairs4;
    for (int u = 0; u < 4; ++u) for (int v = u + 1; v < 4; ++v) pairs4.push_back({u, v});
    int fails4 = 0, pure4 = 0;
    for (int mask = 0; mask < 4096; ++mask) {
        Digraph G(4);
        for (int e = 0; e < 6; ++e) {
            int st = (mask >> (2 * e)) & 3;
            if (st & 1) G.adj[pairs4[e].first] |= (1u << pairs4[e].second);
            if (st & 2) G.adj[pairs4[e].second] |= (1u << pairs4[e].first);
        }
        G.compute_aux();
        vector<uint32_t> qks;
        double mc = eval_g1_simplex(G, qks);
        if (mc < 0.5 - 1e-7) {
            fails4++;
            if (fails4 <= 3) {
                cout << "  n=4 G1 FAIL: mc=" << mc << " sf=" << G.is_source_free()
                     << " indom=" << G.is_indom_free() << " adj=["
                     << G.adj[0] << "," << G.adj[1] << "," << G.adj[2] << "," << G.adj[3] << "]\n";
            }
        }
    }
    cout << "  n=4 (4096 digraphs): G1 simplex fails = " << fails4 << "\n";

    // n=5 oriented: 10 pairs, 3^10 = 59049
    vector<pair<int,int>> pairs5;
    for (int u = 0; u < 5; ++u) for (int v = u + 1; v < 5; ++v) pairs5.push_back({u, v});
    int fails5 = 0, sf_indom_fails5 = 0;
    for (int code = 0; code < 59049; ++code) {
        Digraph G(5);
        int tmp = code;
        for (int e = 0; e < 10; ++e) {
            int st = tmp % 3; tmp /= 3;
            if (st == 1) G.adj[pairs5[e].first] |= (1u << pairs5[e].second);
            else if (st == 2) G.adj[pairs5[e].second] |= (1u << pairs5[e].first);
        }
        G.compute_aux();
        vector<uint32_t> qks;
        double mc = eval_g1_simplex(G, qks);
        if (mc < 0.5 - 1e-7) {
            fails5++;
            bool sfi = G.is_source_free() && G.is_indom_free();
            if (sfi) sf_indom_fails5++;
            if (fails5 <= 3 || (sfi && sf_indom_fails5 <= 3)) {
                cout << "  n=5 G1 FAIL: mc=" << mc << " sf=" << G.is_source_free()
                     << " indom=" << G.is_indom_free() << " adj=[";
                for (int u = 0; u < 5; ++u) cout << G.adj[u] << (u < 4 ? "," : "");
                cout << "]\n";
            }
        }
    }
    cout << "  n=5 oriented (59049): G1 simplex fails = " << fails5
         << " (sf+indom-free: " << sf_indom_fails5 << ")\n";
}

void test_g1_sa() {
    cout << "\n=== 2. SA attacking G1 on n=6,7,8,9 ===\n";
    mt19937 rng(777);
    for (int n : {6, 7, 8, 9}) {
        double best_mc = 1.0;
        Digraph bestG(n);
        int fails = 0;
        for (int r = 0; r < 25; ++r) {
            Digraph G(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (rng() % 100 < 60) {
                        if (rng() & 1) G.adj[u] |= (1u << v);
                        else G.adj[v] |= (1u << u);
                    }
            G.compute_aux();
            vector<uint32_t> qks;
            double cur_mc = eval_g1_simplex(G, qks);
            for (int s = 0; s < 150; ++s) {
                Digraph cand = G;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0) { cand.adj[u] ^= (1u << v); if ((cand.adj[u] >> v) & 1u) cand.adj[v] &= ~(1u << u); }
                else if (op == 1) {
                    bool uv = (cand.adj[u] >> v) & 1u, vu = (cand.adj[v] >> u) & 1u;
                    cand.adj[u] = (cand.adj[u] & ~(1u << v)) | (vu ? (1u << v) : 0u);
                    cand.adj[v] = (cand.adj[v] & ~(1u << u)) | (uv ? (1u << u) : 0u);
                } else { cand.adj[u] &= ~(1u << v); cand.adj[v] &= ~(1u << u); }
                cand.compute_aux();
                double mc = eval_g1_simplex(cand, qks);
                if (mc < best_mc) { best_mc = mc; bestG = cand; }
                if (mc < 0.5 - 1e-7) fails++;
                double temp = 0.05 * pow(0.01, (double)s / 150.0);
                if (mc < cur_mc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_mc - mc) / temp)) {
                    G = cand; cur_mc = mc;
                }
            }
        }
        cout << "  n=" << n << ": best_G1_mc=" << fixed << setprecision(4) << best_mc
             << " fails=" << fails << " sf=" << bestG.is_source_free()
             << " indom=" << bestG.is_indom_free() << " adj=[";
        for (int u = 0; u < n; ++u) cout << bestG.adj[u] << (u + 1 < n ? "," : "");
        cout << "]\n";
    }
}

void test_alpha3_wbalanced() {
    cout << "\n=== 3. Probing w-balanced vertices in indom-free alpha<=3 digraphs ===\n";
    mt19937 rng(999);
    int checked = 0;
    int all_wbal_blocked = 0;
    int no_wbal_with_q_containing_x_ge_half = 0;
    int no_wbal_with_q1cov_ge_half = 0;
    double min_best_q_in_x = 1.0;
    double min_best_q1cov_x = 1.0;
    Digraph worstG;

    for (int n : {7, 8, 9, 10}) {
        for (int trial = 0; trial < 4000; ++trial) {
            Digraph G(n);
            double p = uniform_real_distribution<double>(0.65, 0.92)(rng);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                        if (rng() & 1) G.adj[u] |= (1u << v);
                        else G.adj[v] |= (1u << u);
                    }
            G.compute_aux();
            if (G.alpha() > 3) continue;
            if (!G.is_source_free() || !G.is_indom_free()) continue;
            auto qks = G.find_qks(200);
            int m = (int)qks.size();
            if (m == 0 || m >= 200) continue;
            vector<uint32_t> covs(m);
            vector<vector<double>> M(m, vector<double>(n, 0.0));
            for (int i = 0; i < m; ++i) {
                covs[i] = G.closed_out(qks[i]);
                for (int v = 0; v < n; ++v) if ((covs[i] >> v) & 1u) M[i][v] = 1.0;
            }
            auto sol = solve_game_simplex(M);
            const auto& w = sol.y; // worst-case dual weight!
            checked++;

            bool has_unblocked_wbal = false;
            double best_q_containing_wbal = 0.0;
            double best_q1cov_wbal = 0.0;
            for (int x = 0; x < n; ++x) {
                double wp = 0.0, wm = 0.0;
                for (int v = 0; v < n; ++v) {
                    if ((G.adj[x] >> v) & 1u) wp += w[v];
                    if ((G.in_adj[x] >> v) & 1u) wm += w[v];
                }
                if (wp + 1e-9 < wm) continue; // not w-balanced
                uint32_t B = G.in_adj[x] & ~G.out2[x];
                if (B == 0) has_unblocked_wbal = true;
                for (int i = 0; i < m; ++i) {
                    double cw = 0.0;
                    for (int v = 0; v < n; ++v) if ((covs[i] >> v) & 1u) cw += w[v];
                    if ((qks[i] >> x) & 1u) best_q_containing_wbal = max(best_q_containing_wbal, cw);
                    if ((covs[i] >> x) & 1u) best_q1cov_wbal = max(best_q1cov_wbal, cw);
                }
            }
            if (!has_unblocked_wbal) all_wbal_blocked++;
            if (best_q_containing_wbal < 0.5 - 1e-7) no_wbal_with_q_containing_x_ge_half++;
            if (best_q1cov_wbal < 0.5 - 1e-7) no_wbal_with_q1cov_ge_half++;
            if (best_q_containing_wbal < min_best_q_in_x) {
                min_best_q_in_x = best_q_containing_wbal;
                worstG = G;
            }
            min_best_q1cov_x = min(min_best_q1cov_x, best_q1cov_wbal);
        }
    }
    cout << "  Checked sf+indom-free alpha<=3 digraphs: " << checked << "\n";
    cout << "  All w*-balanced vertices blocked: " << all_wbal_blocked << "\n";
    cout << "  No w*-balanced x has Q ni x with w*(N^+[Q])>=1/2: " << no_wbal_with_q_containing_x_ge_half
         << " (min=" << fixed << setprecision(4) << min_best_q_in_x << ")\n";
    cout << "  No w*-balanced x has Q in Q_1cov(x) with w*(N^+[Q])>=1/2: " << no_wbal_with_q1cov_ge_half
         << " (min=" << min_best_q1cov_x << ")\n";
}

int main() {
    test_g1_exhaustive_n4_n5();
    test_g1_sa();
    test_alpha3_wbalanced();
    return 0;
}
