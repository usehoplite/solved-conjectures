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
    vector<uint32_t> find_qks(int limit = 400) const {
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
    Digraph induced(uint32_t mask, vector<int>& orig_of) const {
        orig_of.clear();
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1u) orig_of.push_back(u);
        Digraph H((int)orig_of.size());
        for (int i = 0; i < H.n; ++i) {
            int u = orig_of[i];
            for (int j = 0; j < H.n; ++j) {
                if ((adj[u] >> orig_of[j]) & 1u) H.adj[i] |= (1u << j);
            }
        }
        H.compute_aux();
        return H;
    }
};

struct GameSol { double val; vector<double> x, y; };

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
        T[i][k + i] = 1.0; T[i][k + m] = 1.0;
    }
    for (int j = 0; j < k; ++j) T[m][j] = -1.0;
    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = k + i;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 15000; ++iter) {
        int enter = -1; double best_rc = -EPS;
        for (int col = 0; col < k + m; ++col)
            if (T[m][col] < best_rc) { best_rc = T[m][col]; enter = col; }
        if (enter == -1) break;
        int leave = -1; double best_ratio = 1e100;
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
    double v_shifted = 1.0 / T[m][k + m];
    GameSol sol;
    sol.val = v_shifted - shift;
    sol.y.assign(k, 0.0);
    for (int i = 0; i < m; ++i) if (basis[i] < k) sol.y[basis[i]] = max(0.0, T[i][k + m] * v_shifted);
    sol.x.assign(m, 0.0);
    for (int i = 0; i < m; ++i) sol.x[i] = max(0.0, T[m][k + i] * v_shifted);
    return sol;
}

GameSol solve_wlqk(const Digraph& G, vector<uint32_t>& qks) {
    qks = G.find_qks(300);
    int m = (int)qks.size();
    vector<vector<double>> M(m, vector<double>(G.n, 0.0));
    for (int i = 0; i < m; ++i) {
        uint32_t cov = G.closed_out(qks[i]);
        for (int v = 0; v < G.n; ++v) if ((cov >> v) & 1u) M[i][v] = 1.0;
    }
    return solve_game_simplex(M);
}

// Check if a digraph G has ANY weight w (tested via worst-case w* and random Dirichlet weights)
// where EVERY w-balanced vertex x in supp(w) fails to have Q in Q(G) with x in Q and w(N^+[Q]) >= 1/2!
void test_wbal_clean_lift_alpha23() {
    cout << "=== 1. Stress-testing w-balanced clean lift ({x} u Q' in Q(H)) on alpha<=2 and alpha<=3 ===\n";
    mt19937 rng(2026);
    for (int max_a : {2, 3}) {
        int graphs_tested = 0;
        int weight_tests = 0;
        int fail_in_x = 0;      // no w-bal x has Q ni x with w(N^+[Q]) >= 1/2
        int fail_1cov_x = 0;    // no w-bal x has Q in Q_1cov(x) with w(N^+[Q]) >= 1/2
        int fail_king_unblk_exists = 0; // graph has NO unblocked or king-unblocked vertex at all
        double min_in_x = 1.0;

        for (int n : {6, 7, 8, 9, 10}) {
            for (int trial = 0; trial < 1200; ++trial) {
                Digraph G(n);
                double p = uniform_real_distribution<double>(0.55, 0.88)(rng);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                            if (rng() & 1) G.adj[u] |= (1u << v);
                            else G.adj[v] |= (1u << u);
                        }
                G.compute_aux();
                if (G.alpha() > max_a) continue;
                if (!G.is_source_free() || !G.is_indom_free()) continue;
                auto qks = G.find_qks(250);
                int m = (int)qks.size();
                if (m == 0 || m >= 250) continue;
                vector<uint32_t> covs(m);
                for (int i = 0; i < m; ++i) covs[i] = G.closed_out(qks[i]);
                graphs_tested++;

                // Check if ANY vertex is unblocked or has EVERY Q' in Q(M(x)) lifting to Q(H)
                bool has_good_v = false;
                uint32_t full = (1u << n) - 1u;
                for (int x = 0; x < n; ++x) {
                    uint32_t B = G.in_adj[x] & ~G.out2[x];
                    if (B == 0) { has_good_v = true; break; }
                    uint32_t Mmask = full & ~((1u << x) | G.adj[x] | G.in_adj[x]);
                    if (Mmask == 0) continue;
                    vector<int> orig;
                    Digraph HM = G.induced(Mmask, orig);
                    auto sub_qks = HM.find_qks(100);
                    bool all_lift = !sub_qks.empty();
                    for (uint32_t sq : sub_qks) {
                        uint32_t q_orig = (1u << x);
                        uint32_t cov2 = G.out2[x];
                        while (sq) {
                            int b = __builtin_ctz(sq);
                            q_orig |= (1u << orig[b]);
                            cov2 |= G.out2[orig[b]];
                            sq &= sq - 1;
                        }
                        if (cov2 != full) { all_lift = false; break; }
                    }
                    if (all_lift) { has_good_v = true; break; }
                }
                if (!has_good_v) fail_king_unblk_exists++;

                // Test 15 random weights (including sparse ones!)
                for (int wt = 0; wt < 15; ++wt) {
                    vector<double> w(n, 0.0);
                    double sum = 0.0;
                    int mode = wt % 3;
                    for (int v = 0; v < n; ++v) {
                        if (mode == 0) w[v] = -log(uniform_real_distribution<double>(1e-6, 1.0)(rng));
                        else if (mode == 1) w[v] = (rng() % 2) ? (double)(1 + rng() % 5) : 0.0;
                        else w[v] = 1.0;
                        sum += w[v];
                    }
                    if (sum <= 0) { w[0] = 1.0; sum = 1.0; }
                    for (int v = 0; v < n; ++v) w[v] /= sum;
                    weight_tests++;

                    double best_in = 0.0, best_1cov = 0.0;
                    for (int x = 0; x < n; ++x) {
                        if (w[x] <= 1e-12) continue;
                        double wp = 0.0, wm = 0.0;
                        for (int v = 0; v < n; ++v) {
                            if ((G.adj[x] >> v) & 1u) wp += w[v];
                            if ((G.in_adj[x] >> v) & 1u) wm += w[v];
                        }
                        if (wp + 1e-9 < wm) continue;
                        for (int i = 0; i < m; ++i) {
                            double cw = 0.0;
                            for (int v = 0; v < n; ++v) if ((covs[i] >> v) & 1u) cw += w[v];
                            if ((qks[i] >> x) & 1u) best_in = max(best_in, cw);
                            if ((covs[i] >> x) & 1u) best_1cov = max(best_1cov, cw);
                        }
                    }
                    if (best_in < 0.5 - 1e-6) fail_in_x++;
                    if (best_1cov < 0.5 - 1e-6) fail_1cov_x++;
                    min_in_x = min(min_in_x, best_in);
                }
            }
        }
        cout << "  alpha<=" << max_a << ": graphs=" << graphs_tested
             << " weight_tests=" << weight_tests
             << " no_alllift_v=" << fail_king_unblk_exists
             << " fail_Q_ni_x=" << fail_in_x << " (min=" << fixed << setprecision(4) << min_in_x << ")"
             << " fail_Q1cov=" << fail_1cov_x << "\n";
    }
}

// SA attacking Engine 2: minimize sum_x w(x) E_{mu'_x}[w(N^+[L_x(Q')])] and max_x E_{mu'_x}[...]
// over both digraph G (n=6,7,8) and weights w!
void sa_attack_cl_lift() {
    cout << "\n=== 2. SA attacking Chvatal-Lovasz Lift Engine (max_x and sum_x w(x)) ===\n";
    mt19937 rng(888);
    for (int n : {6, 7, 8}) {
        double min_max_x = 1.0, min_avg_w = 1.0;
        Digraph bestG(n);
        vector<double> bestW(n, 1.0 / n);
        int evals = 0;
        for (int r = 0; r < 15; ++r) {
            Digraph G(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (rng() % 100 < 70) {
                        if (rng() & 1) G.adj[u] |= (1u << v);
                        else G.adj[v] |= (1u << u);
                    }
            G.compute_aux();
            vector<double> w(n, 1.0 / n);
            auto eval_gw = [&](const Digraph& D, const vector<double>& wt, double& out_max) -> double {
                uint32_t full = (1u << D.n) - 1u;
                double avg = 0.0;
                out_max = 0.0;
                for (int x = 0; x < D.n; ++x) {
                    uint32_t rem = full & ~((1u << x) | D.adj[x]);
                    double ev = 0.0;
                    if (rem == 0) {
                        ev = 1.0;
                    } else {
                        vector<int> orig;
                        Digraph Hx = D.induced(rem, orig);
                        vector<uint32_t> sq;
                        auto ssol = solve_wlqk(Hx, sq);
                        for (int i = 0; i < (int)sq.size(); ++i) {
                            if (ssol.x[i] <= 1e-12) continue;
                            uint32_t qo = 0, qm = sq[i];
                            while (qm) { int b = __builtin_ctz(qm); qo |= (1u << orig[b]); qm &= qm - 1; }
                            uint32_t lifted = (qo & D.in_adj[x]) ? qo : (qo | (1u << x));
                            uint32_t cov = D.closed_out(lifted);
                            double cw = 0.0;
                            for (int v = 0; v < D.n; ++v) if ((cov >> v) & 1u) cw += wt[v];
                            ev += ssol.x[i] * cw;
                        }
                    }
                    out_max = max(out_max, ev);
                    avg += wt[x] * ev;
                }
                return avg;
            };

            double cur_max = 1.0;
            double cur_avg = eval_gw(G, w, cur_max);
            for (int s = 0; s < 120; ++s) {
                Digraph candG = G;
                vector<double> candW = w;
                if (rng() % 2 == 0) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int op = rng() % 3;
                    if (op == 0) { candG.adj[u] ^= (1u << v); if ((candG.adj[u] >> v) & 1u) candG.adj[v] &= ~(1u << u); }
                    else if (op == 1) {
                        bool uv = (candG.adj[u] >> v) & 1u, vu = (candG.adj[v] >> u) & 1u;
                        candG.adj[u] = (candG.adj[u] & ~(1u << v)) | (vu ? (1u << v) : 0u);
                        candG.adj[v] = (candG.adj[v] & ~(1u << u)) | (uv ? (1u << u) : 0u);
                    } else { candG.adj[u] &= ~(1u << v); candG.adj[v] &= ~(1u << u); }
                    candG.compute_aux();
                } else {
                    int u = rng() % n;
                    candW[u] = max(0.0, candW[u] + uniform_real_distribution<double>(-0.2, 0.2)(rng));
                    double sm = accumulate(candW.begin(), candW.end(), 0.0);
                    if (sm <= 1e-9) continue;
                    for (double& x : candW) x /= sm;
                }
                double cm = 1.0;
                double ca = eval_gw(candG, candW, cm);
                evals++;
                if (ca < min_avg_w) { min_avg_w = ca; bestG = candG; bestW = candW; }
                if (cm < min_max_x) min_max_x = cm;
                double temp = 0.04 * pow(0.01, (double)s / 120.0);
                if (ca < cur_avg || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_avg - ca) / temp)) {
                    G = candG; w = candW; cur_avg = ca;
                }
            }
        }
        cout << "  n=" << n << " evals=" << evals
             << " min_avg_w=" << fixed << setprecision(5) << min_avg_w
             << " min_max_x=" << min_max_x << " adj=[";
        for (int u = 0; u < n; ++u) cout << bestG.adj[u] << (u + 1 < n ? "," : "");
        cout << "]\n";
    }
}

int main() {
    test_wbal_clean_lift_alpha23();
    sa_attack_cl_lift();
    return 0;
}
