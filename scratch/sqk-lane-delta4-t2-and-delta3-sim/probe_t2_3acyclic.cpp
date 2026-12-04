#include <iostream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <random>
#include <iomanip>
#include <cassert>
#include <numeric>

using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out_mask, in_mask;
    Digraph(int n_ = 0) : n(n_), out_mask(n_, 0), in_mask(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_mask[u] |= (1ULL << v);
        in_mask[v] |= (1ULL << u);
    }
};

// Check if induced subgraph on mask is acyclic
bool is_acyclic(const Digraph& D, uint64_t mask) {
    uint64_t rem = mask;
    while (rem) {
        uint64_t progress = 0;
        uint64_t t = rem;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.in_mask[u] & rem) == 0) progress |= (1ULL << u);
        }
        if (!progress) return false;
        rem &= ~progress;
    }
    return true;
}

// Find a 3-acyclic partition A[0], A[1], A[2] via backtracking (fast for n <= 20)
bool find_3acyclic(const Digraph& D, vector<uint64_t>& A) {
    A.assign(3, 0);
    auto dfs = [&](auto&& self, int v) -> bool {
        if (v == D.n) return true;
        for (int c = 0; c < 3; ++c) {
            if (is_acyclic(D, A[c] | (1ULL << v))) {
                A[c] |= (1ULL << v);
                if (self(self, v + 1)) return true;
                A[c] &= ~(1ULL << v);
            }
        }
        return false;
    };
    return dfs(dfs, 0);
}

// Out-kernel of an acyclic induced subgraph D[M]:
// Greedily pick sources of D[M] (wait: OUT-kernel = independent set K such that M <= N^+[K],
// i.e. every vertex in M\K has an IN-neighbor in K! Wait: in a DAG, the unique kernel is
// built from sources: pick all sources S0 of D[M], add S0 to K, delete N^+[S0] cap M, repeat!).
uint64_t dag_out_kernel(const Digraph& D, uint64_t M) {
    uint64_t K = 0;
    uint64_t rem = M;
    while (rem) {
        uint64_t srcs = 0;
        uint64_t t = rem;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            if ((D.in_mask[u] & rem) == 0) srcs |= (1ULL << u);
        }
        assert(srcs != 0);
        K |= srcs;
        uint64_t del = srcs;
        t = srcs;
        while (t) {
            int u = __builtin_ctzll(t);
            t &= t - 1;
            del |= D.out_mask[u];
        }
        rem &= ~del;
    }
    return K;
}

// Given a 3-acyclic partition (A0, A1, A2) and a permutation (p0, p1, p2):
// Build a QK from the 3-acyclic out-kernel cascade:
// 1. K0 = out-kernel of A[p0]. Delete N^+[K0] from A[p1], A[p2]?
// Wait: in a 3-acyclic partition, K0 covers A[p0] in 1 step;
// then take K1 = out-kernel of (A[p1] \ N^+[K0] \ N^-(K0))?
// WAIT: If we also exclude N^-(K0) from K1, vertices in A[p1] cap N^-(K0) are NOT covered by K0!
// Instead, standard 2-step QK from 3-acyclic partition (p0, p1, p2):
//   Step 1: K2 = out-kernel of A[p2].
//   Step 2: K1 = out-kernel of (A[p1] \ N^+(K2))? No, if u in K1 and v in K2 and u->v, then u->v violates independence!
//   To keep independence:
//   Take K0 = out-kernel of A[p0].
//   Let R1 = A[p1] \ (N^+[K0] u N^-(K0)) -> wait, vertices in A[p1] cap N^-(K0) might need to be covered!
//   Instead, use the BACKWARD-to-FORWARD kernel cascade (standard 2-KP / 3-acyclic):
//   Let Q_init = out-kernel of A[p0] (covers A[p0] in 1 step).
//   Actually, let's build Q by:
//     S0 = out-kernel of A[p0]
//     S1 = out-kernel of (A[p1] \ N^+[S0])   [note: S1 may have arcs INTO S0! So drop S0 cap N^+(S1) from S0! Wait: if we drop x in S0 that has y->x for y in S1, then y covers x in 1 step and N^+(x) in 2 steps!!]
//     Let Q01 = (S0 \ N^+(S1)) u S1!
//     Check: Q01 is independent! And every vertex of A[p0] u A[p1] is in N^{\le 2}[Q01]!
//     Now for A[p2]: let S2 = out-kernel of (A[p2] \ N^{\le 2}[Q01])? Wait: if we drop Q01 cap N^+(S2), we might lose distance-2 coverage of A[p0]!
//     OH! Look: Q01 covers A[p1] in 1 step, and A[p0] in <=2 steps!
//     Wait: if we ONLY take S2 = out-kernel of (A[p2] \ N^+[Q01]) and drop Q01 cap N^+(S2), could a vertex in A[p0] be at distance 3? YES!
//     Let's test BOTH: (a) 2-stage out-kernel QK (only valid when it's a QK), and (b) greedy completion to QK!
bool is_qk(const Digraph& D, uint64_t Q) {
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    uint64_t cov1 = Q;
    uint64_t t = Q;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        if (D.out_mask[u] & Q) return false;
        cov1 |= D.out_mask[u];
    }
    uint64_t cov2 = cov1;
    t = cov1;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        cov2 |= D.out_mask[u];
    }
    return cov2 == full;
}

// Build a QK from permutation (p0, p1, p2) via 3-stage absorb-replace (exact Chvatal-Lovasz / 3-acyclic):
// Actually: take K0 = out-kernel of A[p0], K1 = out-kernel of A[p1], K2 = out-kernel of A[p2].
// Each K_i is an independent set covering A[p_i] in 1 step.
// Now build a QK of D[K0 u K1 u K2]! Since K0, K1, K2 are 3 independent sets, D[K0 u K1 u K2] is 3-colorable (3-partite)!
// Even simpler: in ANY 3-partite digraph on (K0, K1, K2):
//   Q = K2 u (K1 \ N^+(K2)) u ... wait: if x in K1 has x->y in K2, x is NOT in N^+(K2), so x->y breaks independence!
//   Instead, take Q_K = out-kernel of K0 u K1 u K2? No, K0 u K1 u K2 might have cycles!
//   Wait: EVERY 3-partite digraph has a QK Q_K (in fact, a kernel? No, C_3 has no kernel, only QK).
//   Wait: if Q_K is a QK of D[K0 u K1 u K2], is Q_K a QK of D?!
//   NO! Because K_i covers A[p_i] in 1 step, so if Q_K covers K_i in 2 steps, Q_K covers A[p_i] in 3 steps!
//   To cover A[p_i] in <= 2 steps, Q_K must cover K_i in <= 1 step (i.e. Q_K is an OUT-KERNEL of K0 u K1 u K2)!
//   Wait: let's check on 2-stage: K_a = out-kernel of A[p0], then B = V \ N^+[K_a] is 2-acyclic (A[p1] u A[p2])!
//   AND EVERY 2-ACYCLIC DIGRAPH IS 2-OKP (has an out-kernel K_b? Wait: 2-acyclic is NOT always kernel-perfect, e.g. C_3 is 2-acyclic and has no kernel!).
//   AHA! Let's check what QKs actually appear in the optimal Sim(D') support on random & structured oriented Delta^-<=3 digraphs!

void enum_qks(const Digraph& D, vector<uint64_t>& qks) {
    qks.clear();
    int n = D.n;
    uint64_t full = (1ULL << n) - 1;
    vector<uint64_t> adj_mask(n, 0), reach2(n, 0);
    for (int u = 0; u < n; ++u) {
        adj_mask[u] = D.out_mask[u] | D.in_mask[u] | (1ULL << u);
        uint64_t r1 = D.out_mask[u] | (1ULL << u);
        uint64_t r2 = r1;
        for (int v = 0; v < n; ++v) if ((r1 >> v) & 1) r2 |= D.out_mask[v];
        reach2[u] = r2;
    }
    auto dfs = [&](auto&& self, int start, uint64_t Q, uint64_t forb, uint64_t cov2) -> void {
        if (cov2 == full) qks.push_back(Q);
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

double solve_sim_tstar(const Digraph& D, const vector<uint64_t>& qks, vector<pair<uint64_t, double>>* supp = nullptr) {
    int n = D.n, m = n + 1, K = (int)qks.size();
    if (K == 0) return 1e9;
    const double EPS = 1e-11;
    vector<vector<double>> T(m + 1, vector<double>(K + m + 1, 0.0));
    for (int j = 0; j < K; ++j) {
        uint64_t Q = qks[j];
        int sz = __builtin_popcountll(Q);
        uint64_t cov1 = Q;
        for (int u = 0; u < n; ++u) if ((Q >> u) & 1) cov1 |= D.out_mask[u];
        T[0][j] = -(0.5 - (double)sz / n + 2.0);
        for (int v = 0; v < n; ++v) T[v + 1][j] = -((((cov1 >> v) & 1) ? 0.5 : -0.5) + 2.0);
    }
    for (int i = 0; i < m; ++i) { T[i][K + i] = 1.0; T[i][K + m] = -1.0; }
    for (int j = 0; j < K; ++j) T[m][j] = 1.0;
    vector<int> basis(m);
    iota(basis.begin(), basis.end(), K);
    int cols = K + m;
    for (int iter = 0; iter < 5000; ++iter) {
        int leave = -1; double min_rhs = -EPS;
        for (int i = 0; i < m; ++i) if (T[i][cols] < min_rhs) { min_rhs = T[i][cols]; leave = i; }
        if (leave == -1) break;
        int enter = -1; double best_ratio = 1e300;
        for (int j = 0; j < cols; ++j) {
            if (T[leave][j] < -EPS) {
                double ratio = T[m][j] / (-T[leave][j]);
                if (ratio < best_ratio - 1e-13) { best_ratio = ratio; enter = j; }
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
    double sum_y = -T[m][cols];
    double t_star = 2.0 - 1.0 / sum_y;
    if (supp) {
        supp->clear();
        for (int i = 0; i < m; ++i)
            if (basis[i] < K && T[i][cols] > 1e-9)
                supp->push_back({qks[basis[i]], T[i][cols] / sum_y});
    }
    return t_star;
}

// Test: Does EVERY oriented sink-free Delta^-<=3 digraph have a 2-disjoint-QK N^+-cover?
// Wait: P_7 does NOT (n=7). What about P_7^2 or other 3-regular?
// Better yet: check if Sim(D') holds using ONLY QKs of size <= floor(n/2), OR even ONLY QKs of size <= n/2!
// Wait: on P_7, |Q|=1 <= 7/2.
// What about: Does EVERY oriented sink-free Delta^-<=3 digraph have a 3-acyclic partition? Let's verify on 500 random!
// AND let's test the "Unblocked M-Completion" QKs (or 2-OKP-plus-1 / Peeling)!
// Wait: what if we restrict to QKs built by: pick a vertex v (or out-kernel of A_i) and complete?
int main() {
    // Check P_7^+ (n=14, Paley_7 + 1 private sink per vertex, oriented, Delta^-=3, HAS SINKS)
    Digraph P7p(14);
    for (int u = 0; u < 7; ++u) {
        for (int d : {1, 2, 4}) P7p.add_arc(u, (u + d) % 7);
        P7p.add_arc(u, u + 7);
    }
    vector<uint64_t> qks;
    enum_qks(P7p, qks);
    vector<pair<uint64_t, double>> supp;
    double tp = solve_sim_tstar(P7p, qks, &supp);
    cout << "P_7^+ (n=14, WITH sinks, Delta^-=3): |QKs|=" << qks.size()
         << ", t*=" << fixed << setprecision(6) << tp << ", supp=" << supp.size() << "\n";
    for (auto [Q, p] : supp) {
        cout << "  p=" << p << " |Q|=" << __builtin_popcountll(Q) << " Q={";
        for (int v = 0; v < 14; ++v) if ((Q >> v) & 1) cout << v << ",";
        cout << "}\n";
    }

    // Check 3-acyclic existence & Sim(D') on 500 random oriented sink-free Delta^-<=3 digraphs (n=7..14)
    // AND check if 2-disjoint-QK N^+-cover holds on non-P_7!
    mt19937 rng(777);
    int n_3acyc_fail = 0, n_2disj_fail = 0, n_sim_fail = 0, total = 0;
    double worst_t = -1e9;
    for (int tr = 0; tr < 400; ++tr) {
        int n = 7 + (tr % 8);
        Digraph D(n);
        for (int i = 0; i < n; ++i) D.add_arc(i, (i + 1) % n);
        vector<int> indeg(n, 1);
        for (int e = 0; e < 4 * n; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u == v || indeg[v] >= 3) continue;
            if (((D.out_mask[u] | D.in_mask[u]) >> v) & 1) continue;
            D.add_arc(u, v);
            indeg[v]++;
        }
        vector<uint64_t> A;
        if (!find_3acyclic(D, A)) n_3acyc_fail++;
        enum_qks(D, qks);
        double ts = solve_sim_tstar(D, qks);
        if (ts > worst_t) worst_t = ts;
        if (ts > 1e-7) n_sim_fail++;
        // Check 2-disjoint-QK N^+-cover
        uint64_t full = (1ULL << n) - 1;
        vector<uint64_t> cov1(qks.size());
        for (size_t i = 0; i < qks.size(); ++i) {
            uint64_t c = qks[i];
            for (int u = 0; u < n; ++u) if ((qks[i] >> u) & 1) c |= D.out_mask[u];
            cov1[i] = c;
        }
        bool has2 = false;
        for (size_t i = 0; i < qks.size() && !has2; ++i)
            for (size_t j = i + 1; j < qks.size(); ++j)
                if ((qks[i] & qks[j]) == 0 && (cov1[i] | cov1[j]) == full) { has2 = true; break; }
        if (!has2) n_2disj_fail++;
        total++;
    }
    cout << "400 random ori sf sink-free Delta^-<=3 (n=7..14): "
         << "3acyc_fail=" << n_3acyc_fail
         << ", 2disj_N+cov_fail=" << n_2disj_fail
         << ", sim_fail=" << n_sim_fail
         << ", worst_t*=" << worst_t << "\n";
    return 0;
}
