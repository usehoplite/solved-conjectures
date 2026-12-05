#include <bits/stdc++.h>
using namespace std;

// Exact LP solver (two-phase / dual simplex or primal simplex) for:
// maximize tau
// s.t. sum_j p_j = 1, p_j >= 0
//      sum_j I[v in N+[Q_j]] p_j - tau >= 0   (for all v)
//      sum_j I[v not in Q_j] p_j - tau >= 0   (for all v)
// Equivalently, maximize tau s.t. A p >= tau * 1, 1^T p = 1, p >= 0.
// Since A_{ij} in {0, 1} and sum_j p_j = 1, substituting y_j = p_j / tau (for tau > 0):
// minimize sum_j y_j  s.t.  A y >= 1, y >= 0.
// Then tau* = 1 / (min sum_j y_j)!!
// WAIT: is tau* ALWAYS > 0 for every nonempty source-free digraph?
// If every vertex is in N+[Q] for at least one QK AND not in Q for at least one QK (true if >=2 QKs or not all in Q):
// Even better: in the dual of (min 1^T y s.t. A y >= 1, y >= 0):
//   maximize 1^T z  s.t.  A^T z <= 1, z >= 0.
// Here z has only 2n variables (a_v, b_v), and A^T z <= 1 has m = |QK| constraints!
// Wait: if A has an all-zero row, then tau* = 0 (detectable immediately!).
// Otherwise A has at least one 1 in every row, so max 1^T z is finite and >= 1, and tau* = 1 / (max 1^T z)!
// Solving maximize 1^T z s.t. A^T z <= 1, z >= 0 is a standard simplex with 2n variables and m constraints (or dual with m vars and 2n constraints).
// Even faster: standard primal simplex on (max 1^T z s.t. A^T z <= 1, z >= 0) starts FEASIBLE at z = 0!!
// No Phase I needed! And if m is large, we use pricing / cutting planes (column generation on dual = row generation on primal)!

struct Digraph {
    int n;
    uint16_t out[16];
    uint16_t in[16];
};

inline bool is_sc(const Digraph& D) {
    int n = D.n;
    uint16_t all = (1u << n) - 1;
    uint16_t vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nxt = D.out[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    if (vis != all) return false;
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q);
        q &= q - 1;
        uint16_t nxt = D.in[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == all;
}

inline bool has_3cycle(const Digraph& D) {
    int n = D.n;
    for (int u = 0; u < n; u++) {
        // Check 2-cycle (digon)
        if (D.out[u] & D.in[u]) return true;
        uint16_t nu = D.out[u];
        while (nu) {
            int v = __builtin_ctz(nu);
            nu &= nu - 1;
            if (D.out[v] & D.in[u]) return true;
        }
    }
    return false;
}

inline bool alpha_le_2(const Digraph& D) {
    int n = D.n;
    uint16_t adj[16];
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1u << i);
    uint16_t all = (1u << n) - 1;
    for (int i = 0; i < n; i++) {
        uint16_t non_i = all & ~adj[i];
        while (non_i) {
            int j = __builtin_ctz(non_i);
            non_i &= non_i - 1;
            if (j <= i) continue;
            if (non_i & ~adj[j]) return false; // 3-indep set found
        }
    }
    return true;
}

inline int max_indeg(const Digraph& D) {
    int md = 0;
    for (int i = 0; i < D.n; i++) md = max(md, __builtin_popcount(D.in[i]));
    return md;
}

// Enumerate all QKs via Bron-Kerbosch / recursive independent sets
void get_qks(const Digraph& D, vector<pair<uint16_t, uint16_t>>& qks) {
    qks.clear();
    int n = D.n;
    uint16_t all = (1u << n) - 1;
    uint16_t adj[16];
    for (int i = 0; i < n; i++) adj[i] = D.out[i] | D.in[i] | (1u << i);

    auto dfs = [&](auto&& self, int start, uint16_t mask, uint16_t cand, uint16_t n1) -> void {
        if (mask) {
            uint16_t r1 = mask | n1;
            uint16_t r2 = r1;
            uint16_t tmp = n1;
            while (tmp) {
                int u = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                r2 |= D.out[u];
            }
            if (r2 == all) {
                qks.push_back({mask, r1});
            }
        }
        uint16_t c = cand;
        while (c) {
            int v = __builtin_ctz(c);
            c &= c - 1;
            self(self, v + 1, mask | (1u << v), c & ~adj[v], n1 | D.out[v]);
        }
    };
    dfs(dfs, 0, 0, all, 0);
}

// Fast LP solver for tau*(D):
// Maximize 1^T z s.t. A^T z <= 1, z >= 0, where z in R^{2n} and rows of A^T are QKs.
// Using standard tableau simplex on the active subset of QKs (cutting-plane / row generation).
double solve_tau(int n, const vector<pair<uint16_t, uint16_t>>& qks, bool* strong_p_out = nullptr) {
    int m = (int)qks.size();
    if (m == 0) return 0.0;
    uint16_t all = (1u << n) - 1;

    // Quick check Strong P
    bool sp = false;
    int chk = min(m, 200);
    for (int i = 0; i < chk && !sp; i++) {
        for (int j = i + 1; j < chk; j++) {
            if ((qks[i].first & qks[j].first) == 0 && (qks[i].second | qks[j].second) == all) {
                sp = true; break;
            }
        }
    }
    if (strong_p_out) *strong_p_out = sp;

    // Check if any row of A is all-zero
    uint16_t union_r1 = 0, union_notq = 0;
    for (auto& q : qks) {
        union_r1 |= q.second;
        union_notq |= (all & ~q.first);
    }
    if (union_r1 != all || union_notq != all) return 0.0;

    int V = 2 * n;
    // Maintain active constraints (subset of qks)
    vector<int> active;
    vector<uint8_t> in_active(m, 0);
    // Seed with up to 4*n QKs (first few + greedy)
    for (int i = 0; i < min(m, 3 * n); i++) {
        active.push_back(i);
        in_active[i] = 1;
    }

    vector<double> z(V, 0.0);
    double obj = 0.0;

    for (int iter = 0; iter < 50; iter++) {
        int R = (int)active.size();
        // Solve: maximize sum_{j=0}^{V-1} z_j
        // s.t. sum_{j=0}^{V-1} M[i][j] z_j + s_i = 1, z_j >= 0, s_i >= 0
        // Tableau: (R+1) x (V+1), non-basic = z_0..z_{V-1}, basic = s_0..s_{R-1}
        // Standard compact simplex tableau (R+1 rows, V+1 cols)
        vector<vector<double>> T(R + 1, vector<double>(V + 1, 0.0));
        vector<int> B(R), NB(V);
        for (int i = 0; i < R; i++) {
            B[i] = V + i;
            auto [qmask, r1] = qks[active[i]];
            uint16_t notq = all & ~qmask;
            for (int v = 0; v < n; v++) {
                T[i][v] = (r1 >> v) & 1;
                T[i][n + v] = (notq >> v) & 1;
            }
            T[i][V] = 1.0;
        }
        for (int j = 0; j < V; j++) {
            NB[j] = j;
            T[R][j] = -1.0; // maximize sum z_j -> minimize -sum z_j
        }
        T[R][V] = 0.0;

        // Simplex pivots
        for (int piv = 0; piv < 2000; piv++) {
            int col = -1;
            double best_c = -1e-9;
            for (int j = 0; j < V; j++) {
                if (T[R][j] < best_c) { best_c = T[R][j]; col = j; }
            }
            if (col == -1) break;
            int row = -1;
            double best_ratio = 1e100;
            for (int i = 0; i < R; i++) {
                if (T[i][col] > 1e-9) {
                    double ratio = T[i][V] / T[i][col];
                    if (ratio < best_ratio - 1e-12 || (fabs(ratio - best_ratio) <= 1e-12 && B[i] < B[row])) {
                        best_ratio = ratio;
                        row = i;
                    }
                }
            }
            if (row == -1) { obj = 1e9; break; } // unbounded
            double inv = 1.0 / T[row][col];
            for (int j = 0; j <= V; j++) if (j != col) T[row][j] *= inv;
            T[row][col] = inv;
            for (int i = 0; i <= R; i++) {
                if (i == row) continue;
                double f = T[i][col];
                if (fabs(f) < 1e-14) continue;
                T[i][col] = -f * inv;
                for (int j = 0; j <= V; j++) {
                    if (j != col) T[i][j] -= f * T[row][j];
                }
            }
            swap(B[row], NB[col]);
        }

        obj = T[R][V];
        fill(z.begin(), z.end(), 0.0);
        for (int i = 0; i < R; i++) {
            if (B[i] < V) z[B[i]] = max(0.0, T[i][V]);
        }

        // Find most violated QK constraint
        int worst_q = -1;
        double worst_val = 1.0 + 1e-7;
        for (int q = 0; q < m; q++) {
            if (in_active[q]) continue;
            auto [qmask, r1] = qks[q];
            uint16_t notq = all & ~qmask;
            double val = 0.0;
            for (int v = 0; v < n; v++) {
                if ((r1 >> v) & 1) val += z[v];
                if ((notq >> v) & 1) val += z[n + v];
            }
            if (val > worst_val) {
                worst_val = val;
                worst_q = q;
            }
        }
        if (worst_q == -1) break;
        active.push_back(worst_q);
        in_active[worst_q] = 1;
    }
    return (obj > 1e-9) ? (1.0 / obj) : 0.0;
}

mt19937_64 rng(20261205ULL);

Digraph random_sc(int n, bool allow_digons, bool need_alpha2, bool need_d3, bool need_3acyc) {
    Digraph D;
    D.n = n;
    for (int attempt = 0; attempt < 2000; attempt++) {
        memset(D.out, 0, sizeof(D.out));
        memset(D.in, 0, sizeof(D.in));
        // Start with Hamiltonian cycle
        for (int i = 0; i < n; i++) {
            int j = (i + 1) % n;
            D.out[i] |= (1u << j);
            D.in[j] |= (1u << i);
        }
        double p = need_alpha2 ? 0.65 : (need_d3 ? 0.25 : (need_3acyc ? 0.30 : 0.40));
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if ((D.out[i] >> j) & 1 || (D.out[j] >> i) & 1) continue;
                double r = uniform_real_distribution<double>(0, 1)(rng);
                if (r < p) {
                    if (rng() & 1) { D.out[i] |= (1u << j); D.in[j] |= (1u << i); }
                    else { D.out[j] |= (1u << i); D.in[i] |= (1u << j); }
                    if (allow_digons && !need_3acyc && (rng() % 5 == 0)) {
                        D.out[i] |= (1u << j); D.in[j] |= (1u << i);
                        D.out[j] |= (1u << i); D.in[i] |= (1u << j);
                    }
                }
            }
        }
        if (need_alpha2 && !alpha_le_2(D)) continue;
        if (need_d3 && max_indeg(D) > 3) continue;
        if (need_3acyc && has_3cycle(D)) continue;
        if (is_sc(D)) return D;
    }
    // Fallback: Hamiltonian cycle (valid for general, d3, 3acyc if n>=4)
    memset(D.out, 0, sizeof(D.out));
    memset(D.in, 0, sizeof(D.in));
    for (int i = 0; i < n; i++) {
        int j = (i + 1) % n;
        D.out[i] |= (1u << j);
        D.in[j] |= (1u << i);
    }
    if (need_alpha2) {
        // Make a regular tournament-like graph
        for (int i = 0; i < n; i++) {
            for (int d = 1; d <= (n - 1) / 2; d++) {
                int j = (i + d) % n;
                D.out[i] |= (1u << j);
                D.in[j] |= (1u << i);
            }
        }
    }
    return D;
}

struct SearchResult {
    double best_tau = 1.0;
    Digraph best_D;
    long long evals = 0;
    long long non_sp = 0;
    long long tight_half = 0;
    long long ce_count = 0;
};

SearchResult run_sa(string name, int n, bool allow_digons, bool need_alpha2, bool need_d3, bool need_3acyc, double sec_budget) {
    SearchResult res;
    auto t0 = chrono::steady_clock::now();
    vector<pair<uint16_t, uint16_t>> qks;

    while (true) {
        double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (elapsed >= sec_budget) break;

        Digraph D = random_sc(n, allow_digons, need_alpha2, need_d3, need_3acyc);
        get_qks(D, qks);
        bool sp = false;
        double cur = solve_tau(n, qks, &sp);
        res.evals++;
        if (!sp) res.non_sp++;
        if (cur < res.best_tau) { res.best_tau = cur; res.best_D = D; }
        if (fabs(cur - 0.5) < 1e-6) res.tight_half++;
        if (cur < 0.5 - 1e-6) res.ce_count++;

        for (int step = 0; step < 300; step++) {
            Digraph D2 = D;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            int action = rng() % 3;
            if (!allow_digons) {
                bool uv = (D2.out[u] >> v) & 1;
                bool vu = (D2.out[v] >> u) & 1;
                if (action == 0) { // remove
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                } else if (action == 1) { // u -> v
                    D2.out[u] |= (1u << v); D2.in[v] |= (1u << u);
                    D2.out[v] &= ~(1u << u); D2.in[u] &= ~(1u << v);
                } else { // v -> u
                    D2.out[v] |= (1u << u); D2.in[u] |= (1u << v);
                    D2.out[u] &= ~(1u << v); D2.in[v] &= ~(1u << u);
                }
                if (uv == ((D2.out[u] >> v) & 1) && vu == ((D2.out[v] >> u) & 1)) continue;
            } else {
                D2.out[u] ^= (1u << v);
                D2.in[v] ^= (1u << u);
            }
            if (!is_sc(D2)) continue;
            if (need_alpha2 && !alpha_le_2(D2)) continue;
            if (need_d3 && max_indeg(D2) > 3) continue;
            if (need_3acyc && has_3cycle(D2)) continue;

            get_qks(D2, qks);
            if (qks.empty() || qks.size() > 800) continue;
            double nxt = solve_tau(n, qks, &sp);
            res.evals++;
            if (!sp) res.non_sp++;
            if (fabs(nxt - 0.5) < 1e-6) res.tight_half++;
            if (nxt < 0.5 - 1e-6) res.ce_count++;

            double temp = 0.03 * (1.0 - step / 300.0) + 0.002;
            if (nxt <= cur + 1e-9 || uniform_real_distribution<double>(0, 1)(rng) < exp((cur - nxt) / temp)) {
                D = D2;
                cur = nxt;
                if (cur < res.best_tau) {
                    res.best_tau = cur;
                    res.best_D = D;
                }
            }
        }
    }
    cout << fixed << setprecision(6)
         << "[" << name << "] n=" << n
         << " evals=" << res.evals
         << " min_tau=" << res.best_tau
         << " tight(0.5)=" << res.tight_half
         << " non_SP=" << res.non_sp
         << " CE(<0.5)=" << res.ce_count << "\n";
    if (res.best_tau < 0.5001) {
        cout << "  best_D adj: ";
        for (int i = 0; i < n; i++) cout << res.best_D.out[i] << (i + 1 == n ? "\n" : ",");
    }
    return res;
}

int main() {
    // Run targeted SA across all requested families (~20s total)
    run_sa("n6-digon-SC",   6, true,  false, false, false, 1.5);
    run_sa("n7-ori-SC",     7, false, false, false, false, 2.0);
    run_sa("n8-ori-SC",     8, false, false, false, false, 2.0);
    run_sa("n9-ori-SC",     9, false, false, false, false, 2.0);
    run_sa("n10-ori-SC",   10, false, false, false, false, 2.0);
    run_sa("n8-digon-SC",   8, true,  false, false, false, 1.5);
    run_sa("alpha2-n7",     7, false, true,  false, false, 1.5);
    run_sa("alpha2-n9",     9, false, true,  false, false, 2.0);
    run_sa("alpha2-n11",   11, false, true,  false, false, 2.0);
    run_sa("alpha2-dig-n9", 9, true,  true,  false, false, 1.5);
    run_sa("d3-n8",         8, false, false, true,  false, 1.5);
    run_sa("d3-n10",       10, false, false, true,  false, 1.5);
    run_sa("3acyc-n8",      8, false, false, false, true,  1.5);
    run_sa("3acyc-n10",    10, false, false, false, true,  1.5);
    return 0;
}
