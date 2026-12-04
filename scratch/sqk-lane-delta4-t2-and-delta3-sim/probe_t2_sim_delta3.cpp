#include <iostream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <random>
#include <iomanip>
#include <cassert>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_mask, in_mask;
    Digraph(int n_) : n(n_), out_mask(n_, 0), in_mask(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_mask[u] |= (1ULL << v);
        in_mask[v] |= (1ULL << u);
    }
};

// Enumerate all QKs of D (n <= 24)
void enum_qks(const Digraph& D, vector<uint64_t>& qks) {
    qks.clear();
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> adj_mask(n, 0);
    vector<uint64_t> reach2(n, 0);
    for (int u = 0; u < n; ++u) {
        adj_mask[u] = D.out_mask[u] | D.in_mask[u] | (1ULL << u);
        uint64_t r1 = D.out_mask[u] | (1ULL << u);
        uint64_t r2 = r1;
        for (int v = 0; v < n; ++v) if ((r1 >> v) & 1) r2 |= D.out_mask[v];
        reach2[u] = r2;
    }
    // Branch-and-bound: maintain independent set Q, forbidden mask, covered2 mask
    auto dfs = [&](auto&& self, int start, uint64_t Q, uint64_t forb, uint64_t cov2) -> void {
        if (cov2 == full) {
            qks.push_back(Q);
            // Can still add more independent vertices, though rarely needed for Sim; enumerate all!
        }
        // Prune: check if remaining allowed vertices can cover full \ cov2
        uint64_t uncov = full & ~cov2;
        if (uncov) {
            uint64_t rem = (~forb) & full & ~((1ULL << start) - 1);
            uint64_t can = 0;
            for (int u = start; u < n; ++u) if ((rem >> u) & 1) can |= reach2[u];
            if ((uncov & can) != uncov) return;
        }
        for (int u = start; u < n; ++u) {
            if ((forb >> u) & 1) continue;
            self(self, u + 1, Q | (1ULL << u), forb | adj_mask[u], cov2 | reach2[u]);
        }
    };
    dfs(dfs, 0, 0, 0, 0);
}

// Solve Sim(D) LP via Simplex:
// Find lambda >= 0, sum lambda_j = 1, minimizing t such that:
//   sum_j lambda_j * (|Q_j| / n - 1/2) <= t
//   sum_j lambda_j * (1/2 - 1_{v in N^+[Q_j]}) <= t   for all v in V
// Equivalently, maximize s = -t:
//   sum_j lambda_j * (1/2 - |Q_j|/n) >= s
//   sum_j lambda_j * (1_{v in N^+[Q_j]} - 1/2) >= s   for all v
// Sim(D) holds iff min t <= 0 (i.e. max s >= 0).
// Dual (or primal via standard simplex):
// Let's solve the primal directly with a clean two-phase / big-M or dual simplex!
// Actually, the minimax game with m = n+1 rows (row 0 = size, rows 1..n = vertices)
// and K columns (QKs): max_{lambda in Delta} min_i (A lambda)_i.
// Since A_{ij} in [-1, 1], shift A'_{ij} = A_{ij} + 2 > 0!
// Then max_{lambda in Delta} min_i (A' lambda)_i = v' > 0, and s = v' - 2!
// Standard LP for v': min sum_j y_j s.t. A' y >= 1, y >= 0 => opt = 1 / v'!
// Dual of that: max sum_i x_i s.t. A'^T x <= 1, x >= 0 => opt = 1 / v' (ZERO phase-1 needed since x=0 is feasible!!).
// WHOA!! That's a 20-line exact Simplex with NO Phase 1!!
struct SimLPResult {
    double t_star; // <= 0 means Sim(D) holds
    vector<pair<uint64_t, double>> support;
};

SimLPResult solve_sim_lp(const Digraph& D, const vector<uint64_t>& qks) {
    int n = D.n;
    int m = n + 1; // constraints (rows of A')
    int K = (int)qks.size();
    // Dual LP: max sum_{i=0}^{m-1} x_i  s.t.  sum_i A'_{ij} x_i <= 1  for j=0..K-1, x >= 0.
    // Tableau has K rows (constraints) + 1 objective row, and m + K + 1 columns?
    // Even faster: keep tableau of size (K+1) x (m+1) using revised/compact tableau?
    // Wait: K can be up to a few thousand, while m <= 25!
    // So PRIMAL tableau (m rows, K cols) is MUCH smaller: (m+1) x (K+1) -> NO, wait:
    // If we put the dual in (K+1) x (m+1) nonbasic-only tableau:
    // In standard simplex, when K >> m, solving the DUAL with m variables and K constraints
    // has a basis of size K (huge), whereas solving the PRIMAL (min sum y_j s.t. A' y >= 1, y >= 0)
    // has a basis of size m <= 25!!
    // Better yet: Dual Simplex on (m+1) x (K+1) tableau for:
    //   min sum_{j=0}^{K-1} y_j  s.t.  -A' y + s = -1, y >= 0, s >= 0!
    // Basis size is m <= 25! Initial basis is s_0..s_{m-1} with RHS = -1 (primal infeasible, dual feasible: c_j = 1 >= 0)!
    // Dual Simplex takes ~20-50 pivots and is blazingly fast!
    const double EPS = 1e-11;
    vector<vector<double>> T(m + 1, vector<double>(K + m + 1, 0.0));
    // Row i (0..m-1): -sum_j A'_{ij} y_j + s_i = -1
    for (int j = 0; j < K; ++j) {
        uint64_t Q = qks[j];
        int sz = __builtin_popcountll(Q);
        uint64_t cov1 = Q;
        for (int u = 0; u < n; ++u) if ((Q >> u) & 1) cov1 |= D.out_mask[u];
        double a0 = 0.5 - (double)sz / n + 2.0;
        T[0][j] = -a0;
        for (int v = 0; v < n; ++v) {
            double av = (((cov1 >> v) & 1) ? 0.5 : -0.5) + 2.0;
            T[v + 1][j] = -av;
        }
    }
    for (int i = 0; i < m; ++i) {
        T[i][K + i] = 1.0;
        T[i][K + m] = -1.0;
    }
    // Objective row m: min sum y_j => reduced costs c_j = 1 for j < K, 0 for slacks
    for (int j = 0; j < K; ++j) T[m][j] = 1.0;

    vector<int> basis(m);
    for (int i = 0; i < m; ++i) basis[i] = K + i;

    int cols = K + m;
    for (int iter = 0; iter < 5000; ++iter) {
        // Dual simplex: choose leaving row with most negative RHS
        int leave = -1;
        double min_rhs = -EPS;
        for (int i = 0; i < m; ++i) {
            if (T[i][cols] < min_rhs) { min_rhs = T[i][cols]; leave = i; }
        }
        if (leave == -1) break; // Optimal!
        // Choose entering col j with T[leave][j] < -EPS minimizing T[m][j] / (-T[leave][j])
        int enter = -1;
        double best_ratio = 1e300;
        for (int j = 0; j < cols; ++j) {
            if (T[leave][j] < -EPS) {
                double ratio = T[m][j] / (-T[leave][j]);
                if (ratio < best_ratio - 1e-13) {
                    best_ratio = ratio;
                    enter = j;
                }
            }
        }
        assert(enter != -1);
        double piv = T[leave][enter];
        for (int j = 0; j <= cols; ++j) T[leave][j] /= piv;
        for (int i = 0; i <= m; ++i) {
            if (i == leave) continue;
            double f = T[i][enter];
            if (fabs(f) < 1e-15) continue;
            for (int j = 0; j <= cols; ++j) T[i][j] -= f * T[leave][j];
        }
        basis[leave] = enter;
    }
    // Optimal objective is -T[m][cols] = sum y_j = 1 / v'
    double sum_y = -T[m][cols];
    double v_prime = 1.0 / sum_y;
    double s_star = v_prime - 2.0;
    SimLPResult res;
    res.t_star = -s_star;
    for (int i = 0; i < m; ++i) {
        if (basis[i] < K && T[i][cols] > 1e-9) {
            res.support.push_back({qks[basis[i]], T[i][cols] / sum_y});
        }
    }
    return res;
}

Digraph make_paley7_plus() {
    // Paley_7: vertices 0..6, u->v iff (v-u) mod 7 in {1,2,4}.
    // P_7^+: add 7 vertices 7..13, with i -> i+7 (or i+7 -> i? Wait: P_7^+ in SQK is P_7 + private out-leaves?
    // No, sink-free! In Lane 97/98, P_7^+ has n=14, Delta^-=3, oriented, sink-free, 0 disjoint QKs!
    // Let's check: P_7 has d^-=3, d^+=3. If we attach a private sink, it's not sink-free.
    // Wait: P_7^+ = P_7 with a copy or subdivision? Let's test both P_7 (n=7) and P_7 with 1-in-1-out ears!)
    Digraph D(7);
    for (int u = 0; u < 7; ++u) {
        for (int d : {1, 2, 4}) D.add_arc(u, (u + d) % 7);
    }
    return D;
}

int main() {
    // 1. Test Paley_7 (n=7, oriented, sink-free, Delta^-=3)
    auto P7 = make_paley7_plus();
    vector<uint64_t> qks;
    enum_qks(P7, qks);
    auto res = solve_sim_lp(P7, qks);
    cout << "Paley_7 (n=7): |QKs|=" << qks.size() << ", t*=" << fixed << setprecision(6) << res.t_star
         << " (expected -1/14 = " << -1.0/14.0 << "), supp=" << res.support.size() << "\n";
    for (auto [Q, p] : res.support) {
        cout << "  p=" << p << " Q={";
        for (int v = 0; v < 7; ++v) if ((Q >> v) & 1) cout << v << ",";
        cout << "} (|Q|=" << __builtin_popcountll(Q) << ")\n";
    }

    // 2. Test 6-permutation 3-acyclic out-kernel QKs on random oriented sink-free Delta^-<=3 digraphs!
    // First, let's check what 3-acyclic partition gives on Paley_7:
    // Paley_7 has 3-acyclic partition e.g. {0,1,3}, {2,4,5}, {6} (each induces a tournament/DAG!).
    // Wait: in Paley_7, {0,1,2} has 0->1->2 and 0->2 (a transitive triangle = DAG!).
    // {3,4,5} is a DAG, {6} is a DAG!
    // Let's test the 6 permutations of ANY 3-acyclic partition on Paley_7 and on 200 random oriented sink-free Delta^-<=3 digraphs!
    mt19937 rng(42);
    int tested = 0, sim_fail = 0;
    double worst_t = -1e9;
    for (int trial = 0; trial < 300; ++trial) {
        int n = 8 + (trial % 8); // n = 8..15
        Digraph D(n);
        // Generate random oriented sink-free source-free Delta^-<=3 digraph
        bool ok = false;
        for (int att = 0; att < 50; ++att) {
            D = Digraph(n);
            // Start with a Hamiltonian cycle so source-free & sink-free
            for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
            // Add random arcs keeping oriented and d^- <= 3
            vector<int> indeg(n, 1);
            for (int e = 0; e < 3 * n; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u == v || indeg[v] >= 3) continue;
                if ((D.out_mask[u] >> v) & 1) continue;
                if ((D.out_mask[v] >> u) & 1) continue;
                D.add_arc(u, v);
                indeg[v]++;
            }
            ok = true;
            break;
        }
        if (!ok) continue;
        enum_qks(D, qks);
        if (qks.empty()) continue;
        auto r = solve_sim_lp(D, qks);
        tested++;
        if (r.t_star > worst_t) worst_t = r.t_star;
        if (r.t_star > 1e-7) sim_fail++;
    }
    cout << "Random ori sf sink-free Delta^-<=3 (n=8..15): tested=" << tested
         << ", sim_fail=" << sim_fail << ", worst_t=" << worst_t << "\n";
    return 0;
}
