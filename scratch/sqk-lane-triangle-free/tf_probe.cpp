#include <bits/stdc++.h>
using namespace std;

// Exact LP solver for zero-sum game:
// val = min_{f >= 0, sum f = 1} max_i (A f)_i = max_{mu >= 0, sum mu = 1} min_j (mu^T A)_j
// where A is m x n binary matrix with A[i][j] = 1 iff j in N^+[Q_i].
// Maximize sum y_j subject to A y <= 1, y >= 0 => opt = 1 / val, f = y / opt.
// Dual: minimize sum x_i subject to A^T x >= 1, x >= 0 => opt = 1 / val, mu = x / opt.
struct LPResult {
    double val;
    vector<double> f;
    vector<pair<int,double>> mu;
    bool ok;
};

LPResult solve_game_lp(const vector<uint64_t>& covers, int n) {
    // Deduplicate covers (keep maximal ones only? Or just unique covers; maximal is even smaller!)
    vector<pair<uint64_t, int>> uniq;
    {
        vector<pair<uint64_t, int>> tmp;
        tmp.reserve(covers.size());
        for (int i = 0; i < (int)covers.size(); i++) tmp.push_back({covers[i], i});
        sort(tmp.begin(), tmp.end());
        for (auto &p : tmp) {
            if (uniq.empty() || uniq.back().first != p.first) uniq.push_back(p);
        }
    }
    // Filter to inclusion-maximal covers
    vector<pair<uint64_t, int>> maxc;
    // Sort by popcount descending
    sort(uniq.begin(), uniq.end(), [](auto &a, auto &b){
        return __builtin_popcountll(a.first) > __builtin_popcountll(b.first);
    });
    for (auto &p : uniq) {
        bool sub = false;
        for (auto &q : maxc) {
            if ((p.first & q.first) == p.first) { sub = true; break; }
        }
        if (!sub) maxc.push_back(p);
    }

    int m = (int)maxc.size();
    // Standard simplex: maximize sum_{j=0..n-1} y_j s.t. A y <= 1, y >= 0.
    // Tableau: (m+1) x (n+1), rows 0..m-1 are constraints, row m is objective (-c^T).
    // Actually standard full tableau with nonbasic vars N[0..n-1] and basic vars B[0..m-1].
    vector<vector<double>> T(m + 1, vector<double>(n + 1, 0.0));
    vector<int> B(m), N(n);
    for (int i = 0; i < m; i++) {
        B[i] = n + i;
        uint64_t mask = maxc[i].first;
        for (int j = 0; j < n; j++) {
            T[i][j] = ((mask >> j) & 1ULL) ? 1.0 : 0.0;
        }
        T[i][n] = 1.0;
    }
    for (int j = 0; j < n; j++) {
        N[j] = j;
        T[m][j] = -1.0;
    }
    T[m][n] = 0.0;

    auto pivot = [&](int r, int s) {
        double inv = 1.0 / T[r][s];
        for (int i = 0; i <= m; i++) {
            if (i == r) continue;
            double factor = T[i][s] * inv;
            if (fabs(factor) < 1e-15) continue;
            for (int j = 0; j <= n; j++) {
                if (j != s) T[i][j] -= factor * T[r][j];
            }
            T[i][s] = -factor;
        }
        for (int j = 0; j <= n; j++) {
            if (j != s) T[r][j] *= inv;
        }
        T[r][s] = inv;
        swap(B[r], N[s]);
    };

    const double EPS = 1e-11;
    int max_iters = 50000;
    bool converged = false;
    for (int iter = 0; iter < max_iters; iter++) {
        // Bland's rule for cycling prevention if needed, or Dantzig first then Bland
        int s = -1;
        if (iter < 2000) {
            double best = -EPS;
            for (int j = 0; j < n; j++) {
                if (T[m][j] < best) { best = T[m][j]; s = j; }
            }
        } else {
            int best_id = INT_MAX;
            for (int j = 0; j < n; j++) {
                if (T[m][j] < -EPS && N[j] < best_id) { best_id = N[j]; s = j; }
            }
        }
        if (s == -1) { converged = true; break; }
        int r = -1;
        double min_ratio = 1e300;
        for (int i = 0; i < m; i++) {
            if (T[i][s] > EPS) {
                double ratio = T[i][n] / T[i][s];
                if (ratio < min_ratio - 1e-12 || (fabs(ratio - min_ratio) <= 1e-12 && B[i] < B[r])) {
                    min_ratio = ratio;
                    r = i;
                }
            }
        }
        if (r == -1) break;
        pivot(r, s);
    }

    LPResult res;
    res.ok = false;
    res.val = 0.0;
    if (!converged) return res;

    double opt = T[m][n];
    if (opt <= 1e-12) return res;
    res.val = 1.0 / opt;

    vector<double> y(n, 0.0);
    for (int i = 0; i < m; i++) {
        if (B[i] < n) y[B[i]] = max(0.0, T[i][n]);
    }
    res.f.resize(n);
    double sumf = 0;
    for (int j = 0; j < n; j++) sumf += y[j];
    for (int j = 0; j < n; j++) res.f[j] = y[j] / sumf;

    // Dual variables x_i are in T[m][j] where N[j] == n + i
    double sumx = 0;
    vector<pair<int,double>> mu_raw;
    for (int j = 0; j < n; j++) {
        if (N[j] >= n && T[m][j] > 1e-12) {
            int idx = N[j] - n;
            mu_raw.push_back({maxc[idx].second, T[m][j]});
            sumx += T[m][j];
        }
    }
    for (auto &p : mu_raw) res.mu.push_back({p.first, p.second / sumx});

    // Verify primal & dual
    double p_max = 0.0;
    for (auto &c : maxc) {
        double s = 0.0;
        for (int j = 0; j < n; j++) if ((c.first >> j) & 1ULL) s += res.f[j];
        p_max = max(p_max, s);
    }
    double d_min = 1e9;
    for (int j = 0; j < n; j++) {
        double s = 0.0;
        for (auto &p : res.mu) if ((covers[p.first] >> j) & 1ULL) s += p.second;
        d_min = min(d_min, s);
    }
    res.ok = (fabs(p_max - d_min) < 1e-7 && fabs(p_max - res.val) < 1e-7);
    return res;
}

struct Digraph {
    int n;
    vector<uint64_t> out, in, adj;
    Digraph(int n=0) : n(n), out(n,0), in(n,0), adj(n,0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    bool is_triangle_free() const {
        for (int u = 0; u < n; u++) {
            uint64_t nb = adj[u];
            uint64_t tmp = nb;
            while (tmp) {
                int v = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                if (nb & adj[v]) return false;
            }
        }
        return true;
    }
    // Enumerate all quasi-kernels of induced subgraph on `sub`
    vector<uint64_t> enumerate_qks(uint64_t sub) const {
        vector<uint64_t> qks;
        vector<int> verts;
        for (int v = 0; v < n; v++) if ((sub >> v) & 1ULL) verts.push_back(v);
        // Backtracking independent sets with pruning:
        // Wait: for n <= 24, Bron-Kerbosch-like or simple branch-and-bound on independent sets
        // Even better: maintain `rem` (vertices still available to add to Q) and `cov2` (vertices within dist <= 2 of Q in D[sub])
        // Wait: if some vertex v in sub is not in cov2 AND none of its distance-<=2 in-neighbors in D[sub] are in rem, prune!
        int k = (int)verts.size();
        // Precompute dist<=2 in-neighborhood in D[sub] for each v in sub
        vector<uint64_t> in2_sub(n, 0);
        for (int v : verts) {
            uint64_t in1 = (in[v] & sub) | (1ULL << v);
            uint64_t in2 = in1;
            uint64_t tmp = in1;
            while (tmp) {
                int u = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                in2 |= (in[u] & sub);
            }
            in2_sub[v] = in2;
        }
        vector<uint64_t> out2_sub(n, 0);
        for (int v : verts) {
            uint64_t o1 = (out[v] & sub) | (1ULL << v);
            uint64_t o2 = o1;
            uint64_t tmp = o1;
            while (tmp) {
                int u = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                o2 |= (out[u] & sub);
            }
            out2_sub[v] = o2;
        }

        function<void(uint64_t, uint64_t, uint64_t)> dfs = [&](uint64_t Q, uint64_t rem, uint64_t cov2) {
            uint64_t uncov = sub & ~cov2;
            if (uncov == 0) {
                qks.push_back(Q);
                // Can still add vertices from rem!
                // Wait: actually for LQK we also want larger QKs (supersets), so continue branching on rem
                if (rem == 0) return;
                int v = __builtin_ctzll(rem);
                uint64_t nrem = rem & ~(1ULL << v);
                // branch 1: include v
                dfs(Q | (1ULL << v), nrem & ~adj[v], cov2 | out2_sub[v]);
                // branch 2: exclude v
                dfs(Q, nrem, cov2);
                return;
            }
            // Pick an uncovered vertex u with minimum |(in2_sub[u] & rem)|
            int best_u = -1, best_cnt = 1000;
            uint64_t tmp = uncov;
            while (tmp) {
                int u = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                int cnt = __builtin_popcountll(in2_sub[u] & rem);
                if (cnt == 0) return; // dead end!
                if (cnt < best_cnt) { best_cnt = cnt; best_u = u; if (cnt == 1) break; }
            }
            uint64_t cands = in2_sub[best_u] & rem;
            // Must pick at least one vertex from cands!
            uint64_t excl = 0;
            while (cands) {
                int v = __builtin_ctzll(cands);
                cands &= cands - 1;
                // Pick v (and exclude all previously tried candidates in this loop)
                dfs(Q | (1ULL << v), (rem & ~excl & ~(1ULL << v)) & ~adj[v], cov2 | out2_sub[v]);
                excl |= (1ULL << v);
            }
        };

        dfs(0ULL, sub, 0ULL);
        return qks;
    }

    uint64_t closed_out(uint64_t Q, uint64_t sub) const {
        uint64_t c = Q;
        uint64_t tmp = Q;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            c |= (out[u] & sub);
        }
        return c;
    }

    uint64_t dist2_out(uint64_t Q, uint64_t sub) const {
        uint64_t c1 = closed_out(Q, sub);
        return closed_out(c1, sub);
    }

    // Check M(v) Type-1 bad QK value at vertex v
    double mv_type1_val(int v) const {
        uint64_t full = (1ULL << n) - 1;
        uint64_t Mv = full & ~(adj[v] | (1ULL << v));
        if (Mv == 0) return 0.0;
        auto qks = enumerate_qks(Mv);
        // Which Q' in Q(D[Mv]) are Type-1 bad (i.e., {v} U Q' fails to 2-dominate D)?
        vector<int> mv_verts;
        for (int u = 0; u < n; u++) if ((Mv >> u) & 1ULL) mv_verts.push_back(u);
        int k = (int)mv_verts.size();
        vector<int> pos(n, -1);
        for (int i = 0; i < k; i++) pos[mv_verts[i]] = i;

        vector<uint64_t> bad_covers;
        for (uint64_t Qp : qks) {
            uint64_t S = Qp | (1ULL << v);
            if (dist2_out(S, full) != full) {
                // compress closed_out(Qp, Mv) to 0..k-1
                uint64_t co = closed_out(Qp, Mv);
                uint64_t comp = 0;
                for (int i = 0; i < k; i++) if ((co >> mv_verts[i]) & 1ULL) comp |= (1ULL << i);
                bad_covers.push_back(comp);
            }
        }
        if (bad_covers.empty()) return 0.0;
        // Check if bad_covers even cover all of Mv
        uint64_t uni = 0;
        for (auto c : bad_covers) uni |= c;
        if (uni != ((1ULL << k) - 1)) return 0.0;
        auto lp = solve_game_lp(bad_covers, k);
        return lp.ok ? lp.val : -1.0;
    }
};

Digraph make_circulant(int n, const vector<int>& S) {
    Digraph D(n);
    for (int i = 0; i < n; i++)
        for (int s : S) D.add_arc(i, (i + s + n) % n);
    return D;
}

Digraph orient_edges(int n, const vector<pair<int,int>>& edges, mt19937& rng) {
    Digraph D(n);
    for (auto [u, v] : edges) {
        if (rng() & 1) D.add_arc(u, v);
        else D.add_arc(v, u);
    }
    return D;
}

pair<int, vector<pair<int,int>>> grotzsch() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; i++) {
        e.push_back({i, (i+1)%5});
        e.push_back({5+i, (i+1)%5});
        e.push_back({5+i, (i+4)%5});
        e.push_back({10, 5+i});
    }
    return {11, e};
}

pair<int, vector<pair<int,int>>> chvatal() {
    vector<pair<int,int>> e = {
        {0,1},{0,4},{0,6},{0,9},
        {1,2},{1,5},{1,7},
        {2,3},{2,6},{2,8},
        {3,4},{3,7},{3,9},
        {4,5},{4,8},
        {5,10},{5,11},
        {6,10},{6,11},
        {7,8},{7,11},
        {8,10},
        {9,10},{9,11}
    };
    return {12, e};
}

pair<int, vector<pair<int,int>>> clebsch() {
    // 16 vertices: Z_2^4, adjacent if Hamming weight of xor is 1 or 4
    vector<pair<int,int>> e;
    for (int u = 0; u < 16; u++) {
        for (int v = u + 1; v < 16; v++) {
            int w = __builtin_popcount(u ^ v);
            if (w == 1 || w == 4) e.push_back({u, v});
        }
    }
    return {16, e};
}

pair<int, vector<pair<int,int>>> petersen() {
    vector<pair<int,int>> e;
    for (int i = 0; i < 5; i++) {
        e.push_back({i, (i+1)%5});
        e.push_back({5+i, 5+(i+2)%5});
        e.push_back({i, 5+i});
    }
    return {10, e};
}

int main() {
    cout << fixed << setprecision(6);

    // 1. Test ALL triangle-free oriented circulants for n = 5..21 (deg 1..4)
    cout << "=== 1. TRIANGLE-FREE ORIENTED CIRCULANTS (n=5..21) ===\n";
    double min_circ_val = 2.0;
    string min_circ_name;
    double max_circ_mv = -1.0;
    string max_circ_mv_name;
    int circ_count = 0;

    for (int n = 5; n <= 21; n++) {
        int half = (n - 1) / 2;
        vector<int> gens;
        for (int s = 1; s <= half; s++) gens.push_back(s);
        // Generate all subsets of size 1..4 of gens (with signs)
        int G = (int)gens.size();
        // Enumerate undirected triangle-free circulants first!
        vector<vector<int>> tf_undir;
        for (int sz = 1; sz <= min(4, G); sz++) {
            vector<int> idx(sz);
            iota(idx.begin(), idx.end(), 0);
            while (true) {
                vector<int> S;
                for (int i : idx) S.push_back(gens[i]);
                // Check triangle-free: no a,b,c in +-S with a+b+c = 0 mod n
                vector<int> pm;
                for (int s : S) { pm.push_back(s); pm.push_back(n - s); }
                bool tri = false;
                for (int a : pm) for (int b : pm) for (int c : pm)
                    if ((a + b + c) % n == 0) tri = true;
                if (!tri) tf_undir.push_back(S);

                int p = sz - 1;
                while (p >= 0 && idx[p] == G - sz + p) p--;
                if (p < 0) break;
                idx[p]++;
                for (int j = p + 1; j < sz; j++) idx[j] = idx[j-1] + 1;
            }
        }
        for (auto &U : tf_undir) {
            int sz = (int)U.size();
            // First generator fixed positive by reversal symmetry
            int masks = (1 << (sz - 1));
            for (int mask = 0; mask < masks; mask++) {
                vector<int> S;
                S.push_back(U[0]);
                for (int i = 1; i < sz; i++) {
                    S.push_back(((mask >> (i-1)) & 1) ? (n - U[i]) : U[i]);
                }
                Digraph D = make_circulant(n, S);
                uint64_t full = (1ULL << n) - 1;
                auto qks = D.enumerate_qks(full);
                if (qks.size() > 50000) continue; // skip huge if any
                vector<uint64_t> covers;
                covers.reserve(qks.size());
                for (auto Q : qks) covers.push_back(D.closed_out(Q, full));
                auto lp = solve_game_lp(covers, n);
                if (!lp.ok) { cerr << "LP fail on n=" << n << "\n"; continue; }
                circ_count++;
                string name = "C_" + to_string(n) + "(";
                for (int i = 0; i < sz; i++) name += (i?",":"") + to_string(S[i]);
                name += ")";
                if (lp.val < min_circ_val - 1e-9) {
                    min_circ_val = lp.val;
                    min_circ_name = name;
                }
                if (lp.val < 0.8 + 1e-6) {
                    cout << "  LOW val=" << lp.val << "  " << name << " (qks=" << qks.size() << ")\n";
                }
                // Check M(0) Type-1 barrier (vertex-transitive!)
                double mv = D.mv_type1_val(0);
                if (mv > max_circ_mv + 1e-9) {
                    max_circ_mv = mv;
                    max_circ_mv_name = name;
                }
                if (mv >= 0.499) {
                    cout << "  HIGH M(v) Type-1 val=" << mv << "  " << name << "\n";
                }
            }
        }
    }
    cout << "Tested " << circ_count << " triangle-free oriented circulants (n<=21).\n";
    cout << "Min val_LQK = " << min_circ_val << " on " << min_circ_name << "\n";
    cout << "Max M(v) Type-1 val = " << max_circ_mv << " on " << max_circ_mv_name << "\n\n";

    // 2. Test Petersen, Grotzsch, Chvatal, Clebsch (random orientations)
    cout << "=== 2. NAMED TRIANGLE-FREE GRAPHS (200 random orientations each) ===\n";
    mt19937 rng(20261203);
    vector<pair<string, pair<int, vector<pair<int,int>>>>> fams = {
        {"Petersen", petersen()},
        {"Grotzsch", grotzsch()},
        {"Chvatal", chvatal()},
        {"Clebsch", clebsch()}
    };
    for (auto &[fname, g] : fams) {
        int n = g.first;
        auto &edges = g.second;
        double minv = 2.0;
        double max_min_mv = -1.0; // max over orientations of min_v mv_type1_val(v)
        double max_any_mv = -1.0;
        int trials = (n <= 12) ? 200 : 80;
        for (int t = 0; t < trials; t++) {
            Digraph D = orient_edges(n, edges, rng);
            uint64_t full = (1ULL << n) - 1;
            auto qks = D.enumerate_qks(full);
            vector<uint64_t> covers;
            for (auto Q : qks) covers.push_back(D.closed_out(Q, full));
            auto lp = solve_game_lp(covers, n);
            if (!lp.ok) { cerr << "LP fail on " << fname << "\n"; continue; }
            minv = min(minv, lp.val);
            if (t < 20) {
                double m_min = 2.0;
                for (int v = 0; v < n; v++) {
                    double mv = D.mv_type1_val(v);
                    max_any_mv = max(max_any_mv, mv);
                    m_min = min(m_min, mv);
                }
                max_min_mv = max(max_min_mv, m_min);
            }
        }
        cout << fname << " (n=" << n << ", " << trials << " trials): min val_LQK=" << minv
             << ", max_any_v M(v)_T1=" << max_any_mv << ", max_min_v M(v)_T1=" << max_min_mv << "\n";
    }

    return 0;
}
