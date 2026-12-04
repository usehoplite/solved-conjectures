#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

// Fast double-precision simplex for max_{w in Delta_q} min_{i in [m]} (A w)_i
// A is m x q with entries in {0, 1}
double solve_game_max_min(const vector<vector<double>>& A, vector<double>& w_out) {
    int m = (int)A.size();
    int q = (int)A[0].size();
    // Shift A by +1 so all entries >= 1, then minimize sum y_j s.t. (A+1) y >= 1?
    // Easier: primal is max t s.t. A w >= t, sum w = 1, w >= 0.
    // Substitute y_j = w_j / (t + 1) => minimize sum y_j s.t. (A + 1) y >= 1, y >= 0.
    // Dual of that: maximize sum_{i=0}^{m-1} z_i s.t. (A + 1)^T z <= 1, z >= 0!
    // Standard form for dual (q constraints, m vars + q slacks):
    int R = q, C = m + q;
    vector<vector<double>> tab(R + 1, vector<double>(C + 1, 0.0));
    for (int j = 0; j < q; j++) {
        for (int i = 0; i < m; i++) tab[j][i] = A[i][j] + 1.0;
        tab[j][m + j] = 1.0;
        tab[j][C] = 1.0;
    }
    for (int i = 0; i < m; i++) tab[R][i] = -1.0;
    vector<int> basis(R);
    for (int j = 0; j < q; j++) basis[j] = m + j;

    for (int iter = 0; iter < 5000; iter++) {
        int enter = -1;
        double best_rc = -1e-11;
        for (int c = 0; c < C; c++) {
            if (tab[R][c] < best_rc) {
                best_rc = tab[R][c];
                enter = c;
            }
        }
        if (enter == -1) break;
        int leave = -1;
        double best_rat = 1e100;
        for (int r = 0; r < R; r++) {
            if (tab[r][enter] > 1e-12) {
                double rat = tab[r][C] / tab[r][enter];
                if (rat < best_rat - 1e-12) {
                    best_rat = rat;
                    leave = r;
                }
            }
        }
        if (leave == -1) break;
        double piv = tab[leave][enter];
        for (int c = 0; c <= C; c++) tab[leave][c] /= piv;
        for (int r = 0; r <= R; r++) {
            if (r != leave && fabs(tab[r][enter]) > 1e-14) {
                double f = tab[r][enter];
                for (int c = 0; c <= C; c++) tab[r][c] -= f * tab[leave][c];
            }
        }
        basis[leave] = enter;
    }
    double obj = tab[R][C]; // = sum z_i = 1 / (val + 1)
    if (obj <= 1e-12) return 0.0;
    w_out.assign(q, 0.0);
    double sum_y = 0.0;
    for (int j = 0; j < q; j++) {
        w_out[j] = max(0.0, tab[R][m + j]);
        sum_y += w_out[j];
    }
    if (sum_y > 1e-12) {
        for (int j = 0; j < q; j++) w_out[j] /= sum_y;
    }
    return (1.0 / obj) - 1.0;
}

struct Digraph {
    int n;
    uint32_t adj[20];
    uint32_t in_adj[20];
};

inline uint32_t n1_mask(const Digraph& D, uint32_t S, uint32_t sub) {
    uint32_t out = S;
    uint32_t m = S;
    while (m) {
        int u = __builtin_ctz(m);
        out |= (D.adj[u] & sub);
        m &= m - 1;
    }
    return out;
}

inline uint32_t n2_mask(const Digraph& D, uint32_t S, uint32_t sub) {
    uint32_t a = n1_mask(D, S, sub);
    return n1_mask(D, a, sub);
}

inline bool is_indep(const Digraph& D, uint32_t S) {
    uint32_t m = S;
    while (m) {
        int u = __builtin_ctz(m);
        if (D.adj[u] & S) return false;
        m &= m - 1;
    }
    return true;
}

void enum_qks_rec(const Digraph& D, uint32_t sub, uint32_t avail, uint32_t cur, vector<uint32_t>& out) {
    if (avail == 0) {
        if (n2_mask(D, cur, sub) == sub) out.push_back(cur);
        return;
    }
    int u = __builtin_ctz(avail);
    uint32_t bit = 1u << u;
    // Exclude u
    enum_qks_rec(D, sub, avail ^ bit, cur, out);
    // Include u
    uint32_t nb = (D.adj[u] | D.in_adj[u] | bit);
    enum_qks_rec(D, sub, avail & ~nb, cur | bit, out);
}

vector<uint32_t> get_qks(const Digraph& D, uint32_t sub) {
    vector<uint32_t> out;
    enum_qks_rec(D, sub, sub, 0, out);
    return out;
}

// Compute family of QKs reachable by:
//   mode 0: CL-Any-V (unpruned)
//   mode 1: CL-Any-V-pruned (any D-QK F subseteq L_{v}(Q'))
//   mode 2: Direct-2Step-U U A5-pruned (with D-pruning)
double eval_engine(const Digraph& D, uint32_t Q0_mask, int mode, vector<double>& w_out) {
    uint32_t full = (1u << D.n) - 1u;
    uint32_t U_mask = full ^ Q0_mask;
    vector<uint32_t> allD = get_qks(D, full);
    vector<uint32_t> fam;
    vector<uint8_t> in_fam(allD.size(), 0);

    auto mark_exact = [&](uint32_t F) {
        for (size_t i = 0; i < allD.size(); i++) {
            if (allD[i] == F) {
                in_fam[i] = 1;
                break;
            }
        }
    };
    auto mark_subsets = [&](uint32_t L) {
        for (size_t i = 0; i < allD.size(); i++) {
            if ((allD[i] & ~L) == 0) in_fam[i] = 1;
        }
    };

    if (mode == 0 || mode == 1) {
        for (int v = 0; v < D.n; v++) {
            uint32_t rem = full & ~n1_mask(D, 1u << v, full);
            auto qks = get_qks(D, rem);
            for (uint32_t qp : qks) {
                uint32_t L = qp;
                if ((D.in_adj[v] & qp) == 0) L |= (1u << v);
                if (mode == 0) mark_exact(L);
                else mark_subsets(L);
            }
        }
    } else {
        // mode 2: Direct-2Step-U (any IS S subseteq U) U A5-pruned (any IS S subseteq U, with D-pruning)
        // Enumerate all nonempty IS S subseteq U
        vector<uint32_t> u_is;
        auto dfs_is = [&](auto&& self, uint32_t avail, uint32_t cur) -> void {
            if (avail == 0) {
                if (cur) u_is.push_back(cur);
                return;
            }
            int u = __builtin_ctz(avail);
            uint32_t bit = 1u << u;
            self(self, avail ^ bit, cur);
            self(self, avail & ~(D.adj[u] | D.in_adj[u] | bit), cur | bit);
        };
        dfs_is(dfs_is, U_mask, 0);
        for (uint32_t S : u_is) {
            // A5-pruned
            uint32_t rem1 = full & ~n1_mask(D, S, full);
            auto qks1 = get_qks(D, rem1);
            for (uint32_t qp : qks1) {
                uint32_t L = qp;
                uint32_t ms = S;
                while (ms) {
                    int s = __builtin_ctz(ms);
                    if ((D.in_adj[s] & qp) == 0) L |= (1u << s);
                    ms &= ms - 1;
                }
                mark_subsets(L);
            }
            // Direct-2Step-U
            uint32_t rem2 = full & ~n2_mask(D, S, full);
            auto qks2 = get_qks(D, rem2);
            for (uint32_t qp : qks2) {
                uint32_t F = S | qp;
                if (is_indep(D, F)) mark_subsets(F);
            }
        }
    }

    vector<int> q_verts;
    for (int v = 0; v < D.n; v++) if ((Q0_mask >> v) & 1) q_verts.push_back(v);
    int q = (int)q_verts.size();
    vector<vector<double>> A;
    for (size_t i = 0; i < allD.size(); i++) {
        if (!in_fam[i]) continue;
        vector<double> row(q, 0.0);
        for (int j = 0; j < q; j++) {
            if ((allD[i] >> q_verts[j]) & 1) row[j] = 1.0;
        }
        A.push_back(move(row));
    }
    if (A.empty()) return 1.0;
    return solve_game_max_min(A, w_out);
}

bool is_source_free(const Digraph& D) {
    for (int v = 0; v < D.n; v++) if (D.in_adj[v] == 0) return false;
    return true;
}

int main() {
    mt19937 rng(12345);
    const char* mode_names[3] = {"CL-Any-V (unpruned)", "CL-Any-V-pruned", "Direct-2Step-U U A5-pruned"};
    for (int oriented = 1; oriented >= 0; oriented--) {
        cout << "\n========== " << (oriented ? "ORIENTED" : "DIGONS ALLOWED") << " SA (n=7..12) ==========\n";
        for (int mode = 0; mode < 3; mode++) {
            double best_all = 0.0;
            Digraph bestD{};
            uint32_t bestQ0 = 0;
            int total_evals = 0;
            for (int n : {7, 8, 9, 10, 11}) {
                for (int restart = 0; restart < 25; restart++) {
                    int qsz = max(2, n / 2);
                    uint32_t Q0 = ((1u << qsz) - 1u) << (n - qsz);
                    Digraph D{};
                    D.n = n;
                    for (int u = 0; u < n; u++) D.adj[u] = D.in_adj[u] = 0;
                    // Random valid arcs (no arcs inside Q0)
                    for (int u = 0; u < n; u++) {
                        for (int v = u + 1; v < n; v++) {
                            if (((Q0 >> u) & 1) && ((Q0 >> v) & 1)) continue;
                            int r = rng() % (oriented ? 3 : 4);
                            if (r == 1) { D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u); }
                            else if (r == 2) { D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v); }
                            else if (r == 3) {
                                D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                                D.adj[v] |= (1u << u); D.in_adj[u] |= (1u << v);
                            }
                        }
                    }
                    // Ensure source-free
                    for (int v = 0; v < n; v++) {
                        if (D.in_adj[v] == 0) {
                            int u = rng() % (n - qsz);
                            if (u == v) u = (u + 1) % (n - qsz);
                            D.adj[u] |= (1u << v); D.in_adj[v] |= (1u << u);
                            if (oriented) { D.adj[v] &= ~(1u << u); D.in_adj[u] &= ~(1u << v); }
                        }
                    }
                    vector<double> w;
                    double cur = eval_engine(D, Q0, mode, w);
                    total_evals++;
                    for (int step = 0; step < 120; step++) {
                        int u = rng() % n, v = rng() % n;
                        if (u == v) continue;
                        if (((Q0 >> u) & 1) && ((Q0 >> v) & 1)) continue;
                        Digraph D2 = D;
                        if (oriented) {
                            bool uv = (D2.adj[u] >> v) & 1;
                            bool vu = (D2.adj[v] >> u) & 1;
                            int st = (uv ? 1 : (vu ? 2 : 0));
                            int nst = (st + 1 + (rng() % 2)) % 3;
                            D2.adj[u] &= ~(1u << v); D2.in_adj[v] &= ~(1u << u);
                            D2.adj[v] &= ~(1u << u); D2.in_adj[u] &= ~(1u << v);
                            if (nst == 1) { D2.adj[u] |= (1u << v); D2.in_adj[v] |= (1u << u); }
                            else if (nst == 2) { D2.adj[v] |= (1u << u); D2.in_adj[u] |= (1u << v); }
                        } else {
                            D2.adj[u] ^= (1u << v);
                            D2.in_adj[v] ^= (1u << u);
                        }
                        if (!is_source_free(D2)) continue;
                        double val = eval_engine(D2, Q0, mode, w);
                        total_evals++;
                        double temp = 0.05 * (1.0 - (double)step / 120.0) + 0.002;
                        if (val >= cur || exp((val - cur) / temp) > (double)(rng() % 10000) / 10000.0) {
                            D = D2;
                            cur = val;
                        }
                        if (val > best_all + 1e-9) {
                            best_all = val;
                            bestD = D2;
                            bestQ0 = Q0;
                        }
                    }
                }
            }
            cout << "  " << mode_names[mode] << ": max = " << best_all
                 << " (evals=" << total_evals << ", n=" << bestD.n << ", Q0=" << bestQ0 << ")\n";
            if (best_all > 0.5 + 1e-6) {
                cout << "    FOUND CE! adj = [";
                for (int u = 0; u < bestD.n; u++) cout << bestD.adj[u] << (u + 1 < bestD.n ? "," : "");
                cout << "]\n";
            }
        }
    }
    return 0;
}
