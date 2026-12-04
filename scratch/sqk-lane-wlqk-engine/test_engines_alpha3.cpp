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
    Digraph induced(uint32_t mask, vector<int>& orig_of) const {
        orig_of.clear();
        vector<int> idx(n, -1);
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1u) {
                idx[u] = (int)orig_of.size();
                orig_of.push_back(u);
            }
        }
        Digraph H((int)orig_of.size());
        for (int i = 0; i < H.n; ++i) {
            int u = orig_of[i];
            for (int j = 0; j < H.n; ++j) {
                int v = orig_of[j];
                if ((adj[u] >> v) & 1u) H.adj[i] |= (1u << j);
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
    qks = G.find_qks(400);
    int m = (int)qks.size();
    vector<vector<double>> M(m, vector<double>(G.n, 0.0));
    for (int i = 0; i < m; ++i) {
        uint32_t cov = G.closed_out(qks[i]);
        for (int v = 0; v < G.n; ++v) if ((cov >> v) & 1u) M[i][v] = 1.0;
    }
    return solve_game_simplex(M);
}

// Test Engine 2: Given G and w, for each x in V, let mu'_x be optimal WLQK on H_x = G - N^+[x],
// lift each Q' to L_x(Q') in Q(G), compute E_{mu'_x}[w(N^+[L_x(Q')])].
// Check: (a) max_x E[w(N^+[L_x(Q')])] >= 1/2?
//        (b) sum_x w(x) E[w(N^+[L_x(Q')])] >= 1/2?
//        (c) min_{v in V} sum_x pi_x Pr[v in N^+[L_x(Q')]] (i.e. val_WLQK restricted to U_x L_x(Q(H_x))) >= 1/2?
void test_cl_lift_engine() {
    cout << "=== 1. Testing Chvatal-Lovasz Lift Engine on random digraphs n=5..9 ===\n";
    mt19937 rng(42);
    int tested = 0;
    int fail_max_x = 0, fail_avg_w = 0, fail_union_cl = 0;
    double min_max_x = 1.0, min_avg_w = 1.0, min_union_cl = 1.0;
    Digraph worstAvgG;

    for (int n : {5, 6, 7, 8, 9}) {
        for (int trial = 0; trial < 400; ++trial) {
            Digraph G(n);
            double p = uniform_real_distribution<double>(0.4, 0.9)(rng);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (uniform_real_distribution<double>(0, 1)(rng) < p) {
                        if (rng() & 1) G.adj[u] |= (1u << v);
                        else G.adj[v] |= (1u << u);
                    }
            G.compute_aux();
            if (!G.is_source_free() || !G.is_indom_free()) continue;
            vector<uint32_t> qks;
            auto sol = solve_wlqk(G, qks);
            if (qks.size() >= 400) continue;
            const auto& w = sol.y; // worst-case weight for G!
            tested++;

            uint32_t full = (1u << n) - 1u;
            double best_x_ev = 0.0;
            double avg_w_ev = 0.0;
            vector<uint32_t> cl_lifted;

            for (int x = 0; x < n; ++x) {
                uint32_t rem = full & ~((1u << x) | G.adj[x]);
                double ev_x = 0.0;
                if (rem == 0) {
                    ev_x = 1.0;
                    cl_lifted.push_back(1u << x);
                } else {
                    vector<int> orig;
                    Digraph Hx = G.induced(rem, orig);
                    vector<uint32_t> sub_qks;
                    auto sub_sol = solve_wlqk(Hx, sub_qks);
                    for (int i = 0; i < (int)sub_qks.size(); ++i) {
                        uint32_t q_orig = 0;
                        uint32_t qm = sub_qks[i];
                        while (qm) {
                            int bit = __builtin_ctz(qm);
                            q_orig |= (1u << orig[bit]);
                            qm &= qm - 1;
                        }
                        uint32_t lifted = (q_orig & G.in_adj[x]) ? q_orig : (q_orig | (1u << x));
                        cl_lifted.push_back(lifted);
                        if (sub_sol.x[i] > 1e-12) {
                            uint32_t cov = G.closed_out(lifted);
                            double cw = 0.0;
                            for (int v = 0; v < n; ++v) if ((cov >> v) & 1u) cw += w[v];
                            ev_x += sub_sol.x[i] * cw;
                        }
                    }
                }
                best_x_ev = max(best_x_ev, ev_x);
                avg_w_ev += w[x] * ev_x;
            }
            if (best_x_ev < 0.5 - 1e-6) fail_max_x++;
            if (avg_w_ev < 0.5 - 1e-6) {
                fail_avg_w++;
                if (avg_w_ev < min_avg_w) worstAvgG = G;
            }
            min_max_x = min(min_max_x, best_x_ev);
            min_avg_w = min(min_avg_w, avg_w_ev);

            sort(cl_lifted.begin(), cl_lifted.end());
            cl_lifted.erase(unique(cl_lifted.begin(), cl_lifted.end()), cl_lifted.end());
            vector<vector<double>> Mcl(cl_lifted.size(), vector<double>(n, 0.0));
            for (int i = 0; i < (int)cl_lifted.size(); ++i) {
                uint32_t cov = G.closed_out(cl_lifted[i]);
                for (int v = 0; v < n; ++v) if ((cov >> v) & 1u) Mcl[i][v] = 1.0;
            }
            auto cl_sol = solve_game_simplex(Mcl);
            if (cl_sol.val < 0.5 - 1e-6) fail_union_cl++;
            min_union_cl = min(min_union_cl, cl_sol.val);
        }
    }
    cout << "  Tested sf+indom-free digraphs: " << tested << "\n";
    cout << "  fail_max_x (max_x E_{mu'_x}[w(N^+[L_x(Q')])] < 1/2): " << fail_max_x
         << " (min=" << fixed << setprecision(4) << min_max_x << ")\n";
    cout << "  fail_avg_w (sum_x w(x) E_{mu'_x}[w(N^+[L_x(Q')])] < 1/2): " << fail_avg_w
         << " (min=" << min_avg_w << ")\n";
    cout << "  fail_union_cl (val_WLQK(U_x L_x(Q(H-N^+[x]))) < 1/2): " << fail_union_cl
         << " (min=" << min_union_cl << ")\n";
}

// Test: Can we find ANY sf+indom-free alpha<=2 or alpha<=3 digraph where ALL vertices are blocked?
void hunt_all_blocked_alpha23() {
    cout << "\n=== 2. Hunting ALL-BLOCKED sf+indom-free alpha<=2 and alpha<=3 digraphs ===\n";
    mt19937 rng(31415);
    for (int max_a : {2, 3}) {
        for (int n : {7, 8, 9, 10}) {
            int found = 0;
            double min_val = 1.0;
            Digraph bestG;
            for (int r = 0; r < 40; ++r) {
                Digraph G(n);
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (rng() % 100 < (max_a == 2 ? 78 : 70)) {
                            if (rng() & 1) G.adj[u] |= (1u << v);
                            else G.adj[v] |= (1u << u);
                        }
                G.compute_aux();
                while (G.alpha() > max_a) {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && !((G.undir[u] >> v) & 1u)) {
                        G.adj[u] |= (1u << v);
                        G.compute_aux();
                    }
                }
                auto count_blocked = [](const Digraph& D) {
                    int c = 0;
                    for (int x = 0; x < D.n; ++x) if ((D.in_adj[x] & ~D.out2[x]) != 0) c++;
                    return c;
                };
                int cur_b = count_blocked(G);
                for (int s = 0; s < 300; ++s) {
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
                    if (cand.alpha() > max_a) continue;
                    int cb = count_blocked(cand);
                    if (cb >= cur_b || (rng() % 20 == 0)) { G = cand; cur_b = cb; }
                    if (cb == n && cand.is_source_free() && cand.is_indom_free()) {
                        found++;
                        vector<uint32_t> qks;
                        auto sol = solve_wlqk(cand, qks);
                        if (sol.val < min_val) { min_val = sol.val; bestG = cand; }
                    }
                }
            }
            cout << "  alpha<=" << max_a << " n=" << n << ": all-blocked sf+indom-free found=" << found;
            if (found > 0) cout << " min_val_WLQK=" << fixed << setprecision(4) << min_val;
            cout << "\n";
        }
    }
}

int main() {
    test_cl_lift_engine();
    hunt_all_blocked_alpha23();
    return 0;
}
