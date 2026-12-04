#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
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
    bool is_strongly_connected() const {
        if (n <= 1) return true;
        auto bfs = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u, q = 1u;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                uint32_t nxt = adj[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            return vis == ((1u << n) - 1u);
        };
        return bfs(out) && bfs(in);
    }
};

static uint32_t closed_out(const Digraph& D, uint32_t Q) {
    uint32_t c = Q, m = Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c |= D.out[u]; }
    return c;
}

static bool is_qk(const Digraph& D, uint32_t Q, uint32_t req_mask) {
    uint32_t c1 = closed_out(D, Q);
    uint32_t c2 = c1, m = c1 & ~Q;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; c2 |= D.out[u]; }
    return (c2 & req_mask) == req_mask;
}

static vector<uint32_t> enumerate_qks(const Digraph& D, uint32_t allowed_mask, uint32_t req_mask, int limit = 5000) {
    int n = D.n;
    vector<uint32_t> confl(n, 0);
    for (int i = 0; i < n; ++i) confl[i] = D.out[i] | D.in[i] | (1u << i);
    vector<uint32_t> res;
    auto dfs = [&](auto&& self, uint32_t cur_q, uint32_t avail) -> void {
        if ((int)res.size() >= limit) return;
        if (avail == 0) {
            if (is_qk(D, cur_q, req_mask)) res.push_back(cur_q);
            return;
        }
        int v = __builtin_ctz(avail);
        uint32_t rest = avail & ~(1u << v);
        self(self, cur_q | (1u << v), rest & ~confl[v]);
        self(self, cur_q, rest);
    };
    dfs(dfs, 0u, allowed_mask);
    return res;
}

// Generic LP: maximize sum_{k=0..cols-1} u_k s.t. A_r * u <= 1 (r=0..m-1), u >= 0
// with cutting-plane oracle over a callback that finds max_r (A_r * u).
// Returns 1 / max_obj (= minimax value beta).
template <typename Oracle>
static double solve_minimax_lp(int cols, vector<vector<double>> init_rows, Oracle find_most_violated, vector<double>& dual_out) {
    vector<vector<double>> rows_mat = move(init_rows);
    vector<double> u(cols, 0.0);
    double obj = 0.0;
    for (int outer = 0; outer < 200; ++outer) {
        int rows = (int)rows_mat.size();
        vector<int> B(rows), N(cols);
        for (int k = 0; k < cols; ++k) N[k] = k;
        for (int r = 0; r < rows; ++r) B[r] = cols + r;
        vector<vector<double>> T(rows + 1, vector<double>(cols + 1, 0.0));
        for (int r = 0; r < rows; ++r) {
            for (int k = 0; k < cols; ++k) T[r][k] = rows_mat[r][k];
            T[r][cols] = 1.0;
        }
        for (int k = 0; k < cols; ++k) T[rows][k] = -1.0;
        const double EPS = 1e-11;
        for (int iter = 0; iter < 5000; ++iter) {
            int enter = -1;
            if (iter < 1000) {
                double best = -EPS;
                for (int k = 0; k < cols; ++k) if (T[rows][k] < best) { best = T[rows][k]; enter = k; }
            } else {
                int best_var = 1e9;
                for (int k = 0; k < cols; ++k) if (T[rows][k] < -EPS && N[k] < best_var) { best_var = N[k]; enter = k; }
            }
            if (enter == -1) break;
            int leave = -1; double best_ratio = 1e100;
            for (int r = 0; r < rows; ++r) {
                if (T[r][enter] > EPS) {
                    double ratio = T[r][cols] / T[r][enter];
                    if (ratio < best_ratio - 1e-13 || (fabs(ratio - best_ratio) <= 1e-13 && (leave == -1 || B[r] < B[leave]))) {
                        best_ratio = ratio; leave = r;
                    }
                }
            }
            if (leave == -1) break;
            double piv = T[leave][enter], inv = 1.0 / piv;
            for (int k = 0; k <= cols; ++k) if (k != enter) T[leave][k] *= inv;
            T[leave][enter] = inv;
            for (int r = 0; r <= rows; ++r) {
                if (r == leave) continue;
                double f = T[r][enter];
                if (fabs(f) < 1e-15) continue;
                for (int k = 0; k <= cols; ++k) if (k != enter) T[r][k] -= f * T[leave][k];
                T[r][enter] = -f * inv;
            }
            swap(B[leave], N[enter]);
        }
        fill(u.begin(), u.end(), 0.0);
        for (int r = 0; r < rows; ++r) if (B[r] < cols) u[B[r]] = max(0.0, T[r][cols]);
        obj = T[rows][cols];
        vector<double> new_row;
        double lhs = find_most_violated(u, new_row);
        if (lhs <= 1.0 + 1e-7) break;
        rows_mat.push_back(move(new_row));
    }
    dual_out = u;
    double su = accumulate(u.begin(), u.end(), 0.0);
    if (su > 1e-12) for (double& x : dual_out) x /= su;
    return (obj > 1e-12) ? (1.0 / obj) : 0.0;
}

// Exact Disjoint-Pair StrongSim LP:
// beta_dp = max_{pi over disjoint pairs (Q1, Q2)} min_v 0.5 * E[I(v in N+[Q1]) + I(v in N+[Q2])]
// Dual: min_{w >= 0, sum w = 1} max_{Q1 cap Q2 = 0} 0.5 * (w(N+[Q1]) + w(N+[Q2]))
// Rescaled: max sum u_v s.t. 0.5*(u(N+[Q1]) + u(N+[Q2])) <= 1 for all disjoint (Q1, Q2).
// Holds (>= 1/2) iff max sum u_v <= 2!
static double solve_disj_pair_lp(const Digraph& D, const vector<uint32_t>& qks, vector<double>& w_out) {
    int n = D.n, m = (int)qks.size();
    vector<uint32_t> cov(m);
    for (int i = 0; i < m; ++i) cov[i] = closed_out(D, qks[i]);
    vector<vector<double>> init_rows;
    for (int i = 0; i < m && (int)init_rows.size() < 20; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((qks[i] & qks[j]) == 0) {
                vector<double> row(n, 0.0);
                for (int v = 0; v < n; ++v)
                    row[v] = 0.5 * ((((cov[i] >> v) & 1u) ? 1.0 : 0.0) + (((cov[j] >> v) & 1u) ? 1.0 : 0.0));
                init_rows.push_back(move(row));
                break;
            }
        }
    }
    if (init_rows.empty()) { w_out.assign(n, 0.0); return 0.0; }

    auto oracle = [&](const vector<double>& u, vector<double>& best_row) -> double {
        vector<double> sc(m, 0.0);
        for (int i = 0; i < m; ++i) {
            double s = 0.0;
            for (int v = 0; v < n; ++v) if ((cov[i] >> v) & 1u) s += u[v];
            sc[i] = s;
        }
        // Sort indices by descending sc[i] for fast pruning!
        vector<int> ord(m);
        iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b) { return sc[a] > sc[b]; });
        double best = 0.0;
        int bi = -1, bj = -1;
        for (int a = 0; a < m; ++a) {
            int i = ord[a];
            if (sc[i] <= best) break; // since sc[j] <= sc[i], 0.5*(sc[i]+sc[j]) <= sc[i]
            for (int b = a + 1; b < m; ++b) {
                int j = ord[b];
                double val = 0.5 * (sc[i] + sc[j]);
                if (val <= best) break;
                if ((qks[i] & qks[j]) == 0) {
                    best = val; bi = i; bj = j;
                    break;
                }
            }
        }
        if (bi != -1) {
            best_row.assign(n, 0.0);
            for (int v = 0; v < n; ++v)
                best_row[v] = 0.5 * ((((cov[bi] >> v) & 1u) ? 1.0 : 0.0) + (((cov[bj] >> v) & 1u) ? 1.0 : 0.0));
        }
        return best;
    };
    return solve_minimax_lp(n, move(init_rows), oracle, w_out);
}

static double solve_strongsim_lp_fast(const Digraph& D, const vector<uint32_t>& qks) {
    int n = D.n, m = (int)qks.size();
    if (m == 0) return 0.0;
    vector<uint32_t> cov(m);
    for (int i = 0; i < m; ++i) cov[i] = closed_out(D, qks[i]);
    vector<vector<double>> init_rows;
    int k = min(m, max(2 * n + 2, 20));
    for (int i = 0; i < k; ++i) {
        int idx = (int)((long long)i * m / k);
        vector<double> row(2 * n, 0.0);
        for (int v = 0; v < n; ++v) {
            row[v] = ((cov[idx] >> v) & 1u) ? 1.0 : 0.0;
            row[n + v] = ((qks[idx] >> v) & 1u) ? 0.0 : 1.0;
        }
        init_rows.push_back(move(row));
    }
    auto oracle = [&](const vector<double>& u, vector<double>& best_row) -> double {
        double best = 0.0;
        int bi = -1;
        for (int i = 0; i < m; ++i) {
            double s = 0.0;
            for (int v = 0; v < n; ++v) {
                if ((cov[i] >> v) & 1u) s += u[v];
                if (!((qks[i] >> v) & 1u)) s += u[n + v];
            }
            if (s > best) { best = s; bi = i; }
        }
        if (bi != -1) {
            best_row.assign(2 * n, 0.0);
            for (int v = 0; v < n; ++v) {
                best_row[v] = ((cov[bi] >> v) & 1u) ? 1.0 : 0.0;
                best_row[n + v] = ((qks[bi] >> v) & 1u) ? 0.0 : 1.0;
            }
        }
        return best;
    };
    vector<double> dummy;
    return solve_minimax_lp(2 * n, move(init_rows), oracle, dummy);
}

static Digraph gen_random_sc(int n, bool allow_digons, mt19937& rng) {
    for (int tries = 0; tries < 200; ++tries) {
        Digraph D(n);
        int p_pct = 20 + (rng() % 55);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((int)(rng() % 100) < p_pct) {
                    int r = rng() % (allow_digons ? 5 : 2);
                    if (r == 0 || r == 2) D.add_arc(u, v);
                    else if (r == 1 || r == 3) D.add_arc(v, u);
                    else { D.add_arc(u, v); D.add_arc(v, u); }
                }
        if (D.is_strongly_connected()) return D;
    }
    return Digraph(0);
}

int main() {
    mt19937 rng(7772026);

    cout << "=== TEST 1: Exact Disjoint-Pair StrongSim LP + SA on General SC Cores (n=4..10) ===\n";
    int dp_evals = 0, dp_fails = 0, dp_zero = 0;
    double dp_min = 1.0;
    Digraph dp_best_D;
    vector<double> dp_best_w;
    for (int n = 4; n <= 10; ++n) {
        int restarts = (n <= 8) ? 20 : 10;
        for (int r = 0; r < restarts; ++r) {
            Digraph D = gen_random_sc(n, r % 3 == 0, rng);
            if (D.n == 0) continue;
            uint32_t full = (1u << n) - 1u;
            auto q = enumerate_qks(D, full, full, 3000);
            if ((int)q.size() >= 3000) continue;
            vector<double> w;
            double cur = solve_disj_pair_lp(D, q, w);
            dp_evals++;
            if (cur < dp_min) { dp_min = cur; dp_best_D = D; dp_best_w = w; }
            if (cur < 0.5 - 1e-6) dp_fails++;
            if (cur < 1e-6) dp_zero++;

            for (int step = 0; step < 80; ++step) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (D2.has_arc(u, v)) D2.del_arc(u, v);
                else {
                    if (r % 3 != 0 && D2.has_arc(v, u)) D2.del_arc(v, u);
                    D2.add_arc(u, v);
                }
                if (!D2.is_strongly_connected()) continue;
                auto q2 = enumerate_qks(D2, full, full, 3000);
                if ((int)q2.size() >= 3000) continue;
                vector<double> w2;
                double b2 = solve_disj_pair_lp(D2, q2, w2);
                dp_evals++;
                if (b2 < dp_min) { dp_min = b2; dp_best_D = D2; dp_best_w = w2; }
                if (b2 < 0.5 - 1e-6) dp_fails++;
                if (b2 < 1e-6) dp_zero++;
                double temp = 0.02 * (1.0 - step / 80.0) + 0.001;
                if (b2 <= cur || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - b2) / temp)) {
                    D = D2; cur = b2;
                }
            }
        }
    }
    cout << "Disjoint-Pair SA evals: " << dp_evals << " | fails (<1/2): " << dp_fails
         << " (zero-pair: " << dp_zero << ") | min beta_dp=" << fixed << setprecision(6) << dp_min << "\n";
    if (dp_min < 0.5 - 1e-6) {
        cout << "  FOUND COUNTEREXAMPLE to Disjoint-Pair StrongSim! n=" << dp_best_D.n << "\n  Arcs: ";
        for (int u = 0; u < dp_best_D.n; ++u)
            for (int v = 0; v < dp_best_D.n; ++v) if (dp_best_D.has_arc(u, v)) cout << u << "->" << v << " ";
        auto q = enumerate_qks(dp_best_D, (1u << dp_best_D.n) - 1u, (1u << dp_best_D.n) - 1u);
        double b_ss = solve_strongsim_lp_fast(dp_best_D, q);
        cout << "\n  |Q|=" << q.size() << " | StrongSim beta=" << b_ss << "\n  w*: ";
        for (double x : dp_best_w) cout << setprecision(4) << x << " ";
        cout << "\n";
    }

    cout << "\n=== TEST 2: Deep SA on SC Depth>=3 Cographs (n=6..12, ori & digons) ===\n";
    int cog_evals = 0, cog_fails = 0;
    double cog_min = 1.0;
    for (int n = 6; n <= 12; ++n) {
        for (int t = 0; t < 200; ++t) {
            // Force depth >= 3 cotree: root = JOIN(DISJ(A, B), DISJ(C, D)) or JOIN(JOIN(A,B) U C, D)
            vector<uint32_t> adj(n, 0);
            int s1 = 2 + (rng() % (n - 3));
            for (int u = 0; u < s1; ++u)
                for (int v = s1; v < n; ++v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
            // Left side [0, s1) is DISJ of [0, a) and [a, s1), where [0, a) is JOIN!
            int a = 1 + (rng() % (s1 - 1));
            if (a >= 2) {
                int a1 = 1 + (rng() % (a - 1));
                for (int u = 0; u < a1; ++u)
                    for (int v = a1; v < a; ++v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
            }
            // Right side [s1, n) is DISJ of [s1, b) and [b, n), where [b, n) is JOIN!
            if (n - s1 >= 2) {
                int b = s1 + 1 + (rng() % (n - s1 - 1));
                if (n - b >= 2) {
                    int b1 = b + 1 + (rng() % (n - b - 1));
                    for (int u = b; u < b1; ++u)
                        for (int v = b1; v < n; ++v) { adj[u] |= (1u << v); adj[v] |= (1u << u); }
                }
            }
            bool dig = (t % 2 == 1);
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if ((adj[u] >> v) & 1u) {
                        int r = rng() % (dig ? 5 : 2);
                        if (r == 0 || r == 2) D.add_arc(u, v);
                        else if (r == 1 || r == 3) D.add_arc(v, u);
                        else { D.add_arc(u, v); D.add_arc(v, u); }
                    }
            if (!D.is_strongly_connected()) continue;
            uint32_t full = (1u << n) - 1u;
            auto q = enumerate_qks(D, full, full, 3000);
            if ((int)q.size() >= 3000) continue;
            double b = solve_strongsim_lp_fast(D, q);
            cog_evals++;
            cog_min = min(cog_min, b);
            if (b < 0.5 - 1e-6) cog_fails++;
        }
    }
    cout << "Depth>=3 SC Cographs tested: " << cog_evals << " | StrongSim fails: " << cog_fails
         << " | min beta=" << fixed << setprecision(6) << cog_min << "\n";
    return 0;
}
