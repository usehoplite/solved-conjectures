#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint32_t> out, in;
    Digraph(int n=0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v);
        in[v] |= (1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    uint32_t closed_out(uint32_t mask) const {
        uint32_t s = mask, tmp = mask;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; s |= out[u]; }
        return s;
    }
    bool is_sc() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u;
            queue<int> q; q.push(0);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                uint32_t nb = adj[u] & ~vis;
                while (nb) {
                    int v = __builtin_ctz(nb); nb &= nb - 1;
                    vis |= (1u << v); q.push(v);
                }
            }
            return vis == ((1u << n) - 1);
        };
        return reach(out) && reach(in);
    }
    Digraph induced(uint32_t mask, vector<int>& new_to_old) const {
        new_to_old.clear();
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) new_to_old.push_back(i);
        int m = new_to_old.size();
        Digraph H(m);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (has_arc(new_to_old[i], new_to_old[j])) H.add_arc(i, j);
        return H;
    }
};

static vector<uint32_t> enumerate_qks(const Digraph& D) {
    int n = D.n;
    if (n == 0) return {0};
    uint32_t full = (1u << n) - 1;
    vector<uint32_t> qks;
    vector<uint32_t> sym(n, 0);
    for (int i = 0; i < n; ++i) sym[i] = D.out[i] | D.in[i] | (1u << i);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t avail) {
        uint32_t n1 = D.closed_out(cur);
        uint32_t n2 = D.closed_out(n1);
        if (n2 == full) qks.push_back(cur);
        uint32_t rem = avail;
        while (rem) {
            int u = __builtin_ctz(rem); rem &= rem - 1;
            if (u < idx) continue;
            dfs(u + 1, cur | (1u << u), rem & ~sym[u]);
        }
    };
    dfs(0, 0, full);
    return qks;
}

double solve_lp_max_min(const vector<vector<double>>& A) {
    int m = A.size(); if (m == 0) return 1.0;
    int k = A[0].size(); if (k == 0) return -1e9;
    int rows = k, cols = m;
    vector<vector<double>> T(rows + 1, vector<double>(cols + 1, 0.0));
    for (int j = 0; j < k; ++j) {
        for (int i = 0; i < m; ++i) T[j][i] = A[i][j] + 2.0;
        T[j][cols] = 1.0;
    }
    for (int i = 0; i < m; ++i) T[rows][i] = -1.0;
    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int col = -1; double best = -EPS;
        for (int i = 0; i < cols; ++i) if (T[rows][i] < best) { best = T[rows][i]; col = i; }
        if (col == -1) break;
        int row = -1; double min_ratio = 1e100;
        for (int j = 0; j < rows; ++j) if (T[j][col] > EPS) {
            double ratio = T[j][cols] / T[j][col];
            if (ratio < min_ratio - EPS) { min_ratio = ratio; row = j; }
        }
        if (row == -1) return -1e9;
        double piv = T[row][col];
        for (int i = 0; i <= cols; ++i) T[row][i] /= piv;
        for (int j = 0; j <= rows; ++j) if (j != row) {
            double f = T[j][col]; if (fabs(f) < 1e-14) continue;
            for (int i = 0; i <= cols; ++i) T[j][i] -= f * T[row][i];
        }
    }
    double val = T[rows][cols];
    if (val <= 1e-12) return -1e9;
    return 1.0 / val - 2.0;
}

double strongsim_val(const Digraph& D, const vector<uint32_t>& qks) {
    int n = D.n, k = qks.size();
    if (k == 0) return 0.0;
    vector<vector<double>> A(2 * n, vector<double>(k, 0.0));
    for (int j = 0; j < k; ++j) {
        uint32_t q = qks[j], n1 = D.closed_out(q);
        for (int v = 0; v < n; ++v) {
            A[v][j] = ((n1 >> v) & 1u) ? 1.0 : 0.0;
            A[n + v][j] = ((q >> v) & 1u) ? 0.0 : 1.0;
        }
    }
    return solve_lp_max_min(A);
}

mt19937 rng(777);

// TEST 1: Test if EVERY depth-3 cograph C = (A1 u A2) bowtie (B1 u B2) or general cograph
// satisfies a CLEAN inductive QK lifting!
// WAIT: What about "2-Step Cograph Lifting":
// Suppose C = H_1 bowtie H_2 bowtie ... bowtie H_k.
// For EVERY proper induced subdigraph H_i, we don't just have Q(H_i) --
// we have Forced-Seed StrongSim(H_i, S) for EVERY S >= Src(H_i)!
// WAIT A SECOND!!
// What if we take a QK Q of C inside H_i: it is an independent set of H_i that 2-dominates
// some subset W <= H_i inside H_i, AND the remaining vertices H_i \ W are 2-dominated via
// C \ H_i (i.e., N^+_C(Q) cap (C \ H_i) points into H_i \ W)!!
// Let's check on random depth-3 SC cographs:
// (a) How often does EVERY vertex v in C have a QK Q containing v?
// (b) Can we test "Two-Component Complete Join" C = D1 bowtie D2 where D1, D2 are arbitrary
//     digraphs (NOT just cographs!)? Does StrongSim(C) hold for ALL SC complete joins D1 bowtie D2?
//     Wait: yes, we expect Universal StrongSim to hold for ALL digraphs!
//     What about Disjoint-Pair StrongSim on cographs with larger n=12,13 (targeted constructions)?
// Let's build targeted adversarial depth-3 and depth-4 SC cographs!
Digraph build_cograph_from_pattern(int pat, bool allow_dig) {
    // Pattern 0: (K2 u K2) bowtie (K2 u K2) [n=8]
    // Pattern 1: (K3 u I1) bowtie (K3 u I1) [n=8]
    // Pattern 2: (K3 u K2) bowtie (K3 u K2) [n=10]
    // Pattern 3: (K3 u K3) bowtie (K3 u K3) [n=12]
    // Pattern 4: (K2 u K2 u K2) bowtie (K2 u K2 u K2) [n=12]
    // Pattern 5: ((K2 u I1) bowtie I1) u I1  bowtie  ... [depth 4, n=10]
    // Pattern 6: K3 bowtie (K3 u I1) bowtie (K2 u I1) [n=10]
    vector<vector<int>> adj;
    int n = 0;
    auto init = [&](int N) { n = N; adj.assign(n, vector<int>(n, 0)); };
    auto add_clique = [&](vector<int> vs) {
        for (int u : vs) for (int v : vs) if (u != v) adj[u][v] = 1;
    };
    auto add_join = [&](vector<int> A, vector<int> B) {
        for (int u : A) for (int v : B) adj[u][v] = adj[v][u] = 1;
    };
    if (pat == 0) {
        init(8);
        add_clique({0,1}); add_clique({2,3}); add_clique({4,5}); add_clique({6,7});
        add_join({0,1,2,3}, {4,5,6,7});
    } else if (pat == 1) {
        init(8);
        add_clique({0,1,2}); add_clique({4,5,6});
        add_join({0,1,2,3}, {4,5,6,7});
    } else if (pat == 2) {
        init(10);
        add_clique({0,1,2}); add_clique({3,4}); add_clique({5,6,7}); add_clique({8,9});
        add_join({0,1,2,3,4}, {5,6,7,8,9});
    } else if (pat == 3) {
        init(12);
        add_clique({0,1,2}); add_clique({3,4,5}); add_clique({6,7,8}); add_clique({9,10,11});
        add_join({0,1,2,3,4,5}, {6,7,8,9,10,11});
    } else if (pat == 4) {
        init(10);
        // Depth 4: H1 = ((K2 u I1) bowtie K2) u I1 = 6v, H2 = (K2 u K2) = 4v
        add_clique({0,1}); add_join({0,1,2}, {3,4}); add_clique({3,4});
        add_clique({6,7}); add_clique({8,9});
        add_join({0,1,2,3,4,5}, {6,7,8,9});
    } else {
        init(10);
        // 3 co-components: K3, (K3 u I1), (K2 u I1)
        add_clique({0,1,2}); add_clique({3,4,5}); add_clique({7,8});
        add_join({0,1,2}, {3,4,5,6});
        add_join({0,1,2}, {7,8,9});
        add_join({3,4,5,6}, {7,8,9});
    }
    Digraph D(n);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (adj[i][j]) {
                int r = rng() % (allow_dig ? 3 : 2);
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
                else { D.add_arc(i, j); D.add_arc(j, i); }
            }
    return D;
}

// TEST 2: Test if our NEW Theorem 1.3 (3-Cycle Fan Reduction) works + test 2-vertex cuts!
// Specifically, for a 2-vertex cut {a, b} with arc a -> b and V = {a, b} u V1 u V2 (no arcs V1 <-> V2):
// Can we glue StrongSim(D1) and StrongSim(D2) along {a, b}?
// Let's check what marginal joint distributions on {a, b} occur in StrongSim(D1) and StrongSim(D2)!
int main() {
    cout << "=== TEST 1: Structured Depth-3 & Depth-4 SC Cographs (StrongSim & 2-Disj-QK) ===\n";
    for (int pat = 0; pat < 6; ++pat) {
        int sc_cnt = 0, no_disj = 0, strong_fail = 0;
        double min_sv = 1e9;
        for (int t = 0; t < 400; ++t) {
            Digraph D = build_cograph_from_pattern(pat, t % 4 == 0);
            if (!D.is_sc()) continue;
            sc_cnt++;
            auto qks = enumerate_qks(D);
            bool has_disj = false;
            for (size_t i = 0; i < qks.size() && !has_disj; ++i)
                for (size_t j = i + 1; j < qks.size(); ++j)
                    if ((qks[i] & qks[j]) == 0) { has_disj = true; break; }
            if (!has_disj) no_disj++;
            if (sc_cnt <= 80) {
                double sv = strongsim_val(D, qks);
                min_sv = min(min_sv, sv);
                if (sv < 0.5 - 1e-6) strong_fail++;
            }
        }
        cout << "Pattern " << pat << ": sc=" << sc_cnt << ", no_disj_pair=" << no_disj
             << ", strong_fail=" << strong_fail << " (min_sv=" << min_sv << ")\n";
    }

    cout << "\n=== TEST 2: Test Complete Join of TWO Arbitrary Cographs C = V1 bowtie V2 ===\n";
    // Check: In C = V1 bowtie V2 (SC cograph), how often does EVERY Q1 in Q(D1) satisfy
    // U2(Q1) = empty (so Q1 in Q(C)) OR some Q2 in Q(C[U2]) in Q(C)? (Always by Thm 3!)
    // NOW CHECK: What if we define for ANY vertex v in C:
    //   "v is a 2-king" <=> {v} in Q(C).
    // More generally, what is the SIMPLEST property of C = H_1 bowtie H_2 ... bowtie H_k
    // that distinguishes cographs from P7^{<->} bowtie {x}?
    // Let's check: on ALL 6 patterns above, how often does C have a QK Q* of size 1, or
    // how often does C have TWO DISJOINT QKs Q1, Q2 with N+[Q1] u N+[Q2] = V(C) (2-Disj-QK N+-Cover)?!
    for (int pat = 0; pat < 6; ++pat) {
        int sc_cnt = 0, cover_fail = 0;
        for (int t = 0; t < 400; ++t) {
            Digraph D = build_cograph_from_pattern(pat, false);
            if (!D.is_sc()) continue;
            sc_cnt++;
            auto qks = enumerate_qks(D);
            uint32_t full = (1u << D.n) - 1;
            vector<uint32_t> n1(qks.size());
            for (size_t i = 0; i < qks.size(); ++i) n1[i] = D.closed_out(qks[i]);
            bool has_cov = false;
            for (size_t i = 0; i < qks.size() && !has_cov; ++i)
                for (size_t j = i + 1; j < qks.size(); ++j)
                    if ((qks[i] & qks[j]) == 0 && (n1[i] | n1[j]) == full) { has_cov = true; break; }
            if (!has_cov) cover_fail++;
        }
        cout << "Pattern " << pat << " (oriented): sc=" << sc_cnt << ", 2-Disj-QK N+-Cover fails=" << cover_fail << "\n";
    }
    return 0;
}
