#include <iostream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <random>
#include <map>
#include <iomanip>
#include <cassert>

using namespace std;

// Fast dense two-phase simplex for small zero-sum skew-symmetric game:
// Find pi >= 0, sum(pi) = 1 such that M^T pi >= 0 (i.e. sum_a pi[a] M[a][b] >= 0 for all b).
// Since M is skew-symmetric, game value is 0!
// We maximize t s.t. sum_a pi[a] M[a][b] >= t, sum_a pi[a] = 1, pi >= 0.
// Actually even simpler: maximize sum_a x[a] s.t. (M^T + J) x >= 1?
// Wait: M[a][b] in {-1, 0, 1}. Shift by +1: M'[a][b] = M[a][b] + 1 >= 0!
// Then min sum_a x[a] s.t. sum_a x[a] (M[a][b] + 1) >= 1, x >= 0!
// Since game value of M is 0, game value of M+1 is 1, so min sum(x) = 1, and pi = x / sum(x) = x!
// Wait: let's solve dual: max sum_b y[b] s.t. sum_b (M[a][b] + 1) y[b] <= 1, y >= 0!
// In dual, all RHS = 1 >= 0, so ZERO Phase 1 needed!! Just ONE simplex phase!!
// Wait: in the dual, (M + J) y <= 1, max 1^T y. Since M is skew-symmetric,
// an optimal primal solution x is read directly from the final dual reduced costs (shadow prices)
// of the slack variables! Wait: let's be careful:
// Primal: min 1^T x s.t. (M^T + J) x >= 1, x >= 0.
// Dual:   max 1^T y s.t. (M + J) y <= 1, y >= 0.
// And because M^T = -M, if y is optimal for (M + J) y <= 1, then sum_b y[b] = 1 and
// for all a: sum_b (M[a][b] + 1) y[b] <= 1 => sum_b M[a][b] y[b] <= 0 => sum_b y[b] M[b][a] >= 0!!
// WHOA!! y ITSELF IS ALREADY AN OPTIMAL STRATEGY pi!!
// Check: sum_b y[b] M[b][a] = -sum_b M[a][b] y[b] >= 0!! AND sum_b y[b] = 1, y >= 0!!
// THAT'S ONE SINGLE PHASE-2 SIMPLEX WITH NO ARTIFICIAL VARIABLES!!

vector<double> solve_skew_game(const vector<vector<double>>& M) {
    int n = (int)M.size();
    if (n == 0) return {};
    if (n == 1) return {1.0};
    // Maximize sum_{j=0}^{n-1} y_j  s.t.  sum_j (M[i][j] + 1) y_j + s_i = 1, y >= 0, s >= 0.
    int cols = 2 * n;
    vector<vector<double>> tab(n + 1, vector<double>(cols + 1, 0.0));
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) tab[i][j] = M[i][j] + 1.0;
        tab[i][n + i] = 1.0;
        tab[i][cols] = 1.0;
    }
    for (int j = 0; j < n; j++) tab[n][j] = -1.0; // minimize -sum y_j
    vector<int> basis(n);
    for (int i = 0; i < n; i++) basis[i] = n + i;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; iter++) {
        // Bland's rule
        int enter = -1;
        for (int j = 0; j < cols; j++) {
            if (tab[n][j] < -1e-9) { enter = j; break; }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_ratio = 1e100;
        for (int i = 0; i < n; i++) {
            if (tab[i][enter] > 1e-9) {
                double ratio = max(0.0, tab[i][cols]) / tab[i][enter];
                if (leave == -1 || ratio < best_ratio - 1e-11 || (fabs(ratio - best_ratio) <= 1e-11 && basis[i] < basis[leave])) {
                    best_ratio = ratio;
                    leave = i;
                }
            }
        }
        if (leave == -1) break;
        double pv = tab[leave][enter];
        for (int j = 0; j <= cols; j++) tab[leave][j] /= pv;
        for (int i = 0; i <= n; i++) {
            if (i != leave && fabs(tab[i][enter]) > 1e-13) {
                double f = tab[i][enter];
                for (int j = 0; j <= cols; j++) tab[i][j] -= f * tab[leave][j];
            }
        }
        basis[leave] = enter;
    }
    vector<double> pi(n, 0.0);
    double s = 0.0;
    for (int i = 0; i < n; i++) {
        if (basis[i] < n) {
            pi[basis[i]] = max(0.0, tab[i][cols]);
            s += pi[basis[i]];
        }
    }
    assert(isfinite(s) && s > 1e-9);
    for (double& v : pi) v /= s;
    for (int b = 0; b < n; b++) {
        double val = 0.0;
        for (int a = 0; a < n; a++) val += pi[a] * M[a][b];
        assert(val >= -1e-6);
    }
    return pi;
}

struct Digraph {
    int n;
    vector<uint32_t> out; // bitmask of out-neighbors
    vector<uint32_t> in;  // bitmask of in-neighbors
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool is_source_free() const {
        for (int v = 0; v < n; v++) if (in[v] == 0) return false;
        return true;
    }
    uint32_t npp_closed(int v, uint32_t mask) const {
        uint32_t r = (1u << v) | (out[v] & mask);
        uint32_t tmp = out[v] & mask;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            r |= (out[u] & mask);
            tmp &= tmp - 1;
        }
        return r & mask;
    }
};

// Compute exact distribution over QKs (bitmask -> prob) for recursive Bipartisan-Pivot CL variants.
// mode:
//   0 = B1: Bipartisan-Pivot Standard CL (M1 game, delete N^+[a], recurse, add a if Q' cap N^-(a) == empty)
//   1 = B2-King: if a is a king of H[mask], return {a}; else B1
//   2 = B5-2StepRepair: M1 game, delete N^{++}[a], recurse to Q'; if Q' cap N^-(a) == empty return Q' u {a};
//                       else recurse on mask \ N^{++}[Q'] and merge!
//   3 = M2-King: use M2(a,b) = 1[b in N^{++}[a]] - 1[a in N^{++}[b]] instead of M1, stop at king else B1
struct Memo {
    const Digraph& D;
    int mode;
    map<uint32_t, map<uint32_t, double>> cache;

    const map<uint32_t, double>& solve(uint32_t mask) {
        auto it = cache.find(mask);
        if (it != cache.end()) return it->second;
        map<uint32_t, double> dist;
        if (mask == 0) {
            dist[0] = 1.0;
            return cache[mask] = move(dist);
        }
        vector<int> verts;
        for (int v = 0; v < D.n; v++) if (mask & (1u << v)) verts.push_back(v);
        int k = (int)verts.size();
        if (k == 1) {
            dist[mask] = 1.0;
            return cache[mask] = move(dist);
        }
        // Build skew-symmetric game matrix on H[mask]
        vector<vector<double>> M(k, vector<double>(k, 0.0));
        if (mode != 3) {
            for (int i = 0; i < k; i++) {
                int u = verts[i];
                for (int j = 0; j < k; j++) {
                    int v = verts[j];
                    int uv = (D.out[u] >> v) & 1;
                    int vu = (D.out[v] >> u) & 1;
                    M[i][j] = (double)(uv - vu);
                }
            }
        } else {
            vector<uint32_t> npp(k);
            for (int i = 0; i < k; i++) npp[i] = D.npp_closed(verts[i], mask);
            for (int i = 0; i < k; i++) {
                for (int j = 0; j < k; j++) {
                    int uv = (npp[i] >> verts[j]) & 1;
                    int vu = (npp[j] >> verts[i]) & 1;
                    M[i][j] = (double)(uv - vu);
                }
            }
        }
        vector<double> pi = solve_skew_game(M);
        for (int i = 0; i < k; i++) {
            if (pi[i] < 1e-12) continue;
            int a = verts[i];
            uint32_t npp_a = D.npp_closed(a, mask);
            if ((mode == 1 || mode == 3) && npp_a == mask) {
                dist[1u << a] += pi[i];
                continue;
            }
            if (mode == 2) {
                uint32_t rem = mask & ~npp_a;
                const auto& sub = solve(rem);
                for (auto& [Q, p] : sub) {
                    if ((Q & D.in[a]) == 0) {
                        dist[Q | (1u << a)] += pi[i] * p;
                    } else {
                        // Compute N^{++}[Q] inside mask
                        uint32_t cov = 0;
                        uint32_t tmp = Q;
                        while (tmp) {
                            int u = __builtin_ctz(tmp);
                            cov |= D.npp_closed(u, mask);
                            tmp &= tmp - 1;
                        }
                        uint32_t rem2 = mask & ~cov;
                        if (rem2 == 0) {
                            dist[Q] += pi[i] * p;
                        } else {
                            // Repair by recursing on rem2 (note: vertices in rem2 cannot have arcs from Q,
                            // wait: could rem2 have arcs TO Q? If u in rem2 has u -> q in Q, then adding u breaks IS!
                            // So to stay valid QK, simply fall back to standard CL on mask \ N^+[a]!)
                            uint32_t rem1 = mask & ~((1u << a) | D.out[a]);
                            const auto& sub1 = solve(rem1);
                            for (auto& [Q1, p1] : sub1) {
                                uint32_t Qf = ((Q1 & D.in[a]) == 0) ? (Q1 | (1u << a)) : Q1;
                                dist[Qf] += pi[i] * p * p1;
                            }
                        }
                    }
                }
                continue;
            }
            // Standard CL recursion on mask \ N^+[a]
            uint32_t rem = mask & ~((1u << a) | D.out[a]);
            const auto& sub = solve(rem);
            for (auto& [Q, p] : sub) {
                uint32_t Qf = ((Q & D.in[a]) == 0) ? (Q | (1u << a)) : Q;
                dist[Qf] += pi[i] * p;
            }
        }
        return cache[mask] = move(dist);
    }
};

pair<double, double> eval_dist(const Digraph& D, int mode) {
    Memo memo{D, mode, {}};
    uint32_t full = (1u << D.n) - 1;
    const auto& dist = memo.solve(full);
    vector<double> p_inQ(D.n, 0.0), p_inNp(D.n, 0.0);
    for (auto& [Q, prob] : dist) {
        uint32_t npQ = Q;
        uint32_t tmp = Q;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            p_inQ[u] += prob;
            npQ |= D.out[u];
            tmp &= tmp - 1;
        }
        for (int v = 0; v < D.n; v++) {
            if (npQ & (1u << v)) p_inNp[v] += prob;
        }
    }
    double min_wlqk = 1.0, max_fsqk = 0.0;
    for (int v = 0; v < D.n; v++) {
        min_wlqk = min(min_wlqk, p_inNp[v]);
        max_fsqk = max(max_fsqk, p_inQ[v]);
    }
    return {min_wlqk, max_fsqk};
}

int main() {
    const char* mnames[4] = {"B1_StdCL", "B2_KingCL", "B5_2Step", "M2_KingCL"};
    mt19937 rng(2026);

    cout << "=== TARGET 2: Bipartisan-Pivot CL Random + SA Search (n=4..10) ===\n";
    for (int mode = 0; mode < 4; mode++) {
        double worst_wlqk = 1.0;
        double worst_fsqk = 0.0;
        int wlqk_fails = 0, fsqk_fails = 0, total = 0, sf_total = 0;
        Digraph best_w_D, best_f_D;
        for (int n = 4; n <= 9; n++) {
            int trials = (n <= 7) ? 300 : (n == 8 ? 120 : 40);
            for (int t = 0; t < trials; t++) {
                double p = uniform_real_distribution<double>(0.15, 0.75)(rng);
                Digraph D(n);
                for (int u = 0; u < n; u++)
                    for (int v = 0; v < n; v++)
                        if (u != v && uniform_real_distribution<double>(0, 1)(rng) < p)
                            D.add_arc(u, v);
                auto [wval, fval] = eval_dist(D, mode);
                total++;
                if (wval < worst_wlqk) { worst_wlqk = wval; best_w_D = D; }
                if (wval < 0.5 - 1e-9) wlqk_fails++;
                if (D.is_source_free()) {
                    sf_total++;
                    if (fval > worst_fsqk) { worst_fsqk = fval; best_f_D = D; }
                    if (fval > 0.5 + 1e-9) fsqk_fails++;
                }
            }
        }
        cout << left << setw(12) << mnames[mode]
             << " | WLQK fails: " << setw(4) << wlqk_fails << "/" << total
             << " (min=" << fixed << setprecision(5) << worst_wlqk << ", n=" << best_w_D.n << ")"
             << " | FSQK fails: " << setw(4) << fsqk_fails << "/" << sf_total
             << " (max=" << worst_fsqk << ", n=" << best_f_D.n << ")\n";
        if (wlqk_fails > 0) {
            cout << "   Worst WLQK arcs (n=" << best_w_D.n << "): ";
            for (int u = 0; u < best_w_D.n; u++)
                for (int v = 0; v < best_w_D.n; v++)
                    if ((best_w_D.out[u] >> v) & 1) cout << "(" << u << "," << v << ") ";
            cout << "\n";
        }
        if (fsqk_fails > 0) {
            cout << "   Worst FSQK arcs (n=" << best_f_D.n << "): ";
            for (int u = 0; u < best_f_D.n; u++)
                for (int v = 0; v < best_f_D.n; v++)
                    if ((best_f_D.out[u] >> v) & 1) cout << "(" << u << "," << v << ") ";
            cout << "\n";
        }
    }
    return 0;
}
