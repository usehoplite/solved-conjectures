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
    void del_arc(int u, int v) {
        out[u] &= ~(1u << v);
        in[v] &= ~(1u << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool is_sc() const {
        if (n <= 1) return true;
        auto reach = [&](const vector<uint32_t>& adj) {
            uint32_t vis = 1u;
            queue<int> q; q.push(0);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                uint32_t nb = adj[u] & ~vis;
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= nb - 1;
                    vis |= (1u << v);
                    q.push(v);
                }
            }
            return vis == ((1u << n) - 1);
        };
        return reach(out) && reach(in);
    }
    Digraph induced(uint32_t mask, vector<int>& old_to_new, vector<int>& new_to_old) const {
        old_to_new.assign(n, -1);
        new_to_old.clear();
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1u) {
            old_to_new[i] = new_to_old.size();
            new_to_old.push_back(i);
        }
        int m = new_to_old.size();
        Digraph H(m);
        for (int i = 0; i < m; ++i) {
            int u = new_to_old[i];
            for (int j = 0; j < m; ++j) {
                int v = new_to_old[j];
                if (has_arc(u, v)) H.add_arc(i, j);
            }
        }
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
        uint32_t n1 = cur, tmp = cur;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[u]; }
        uint32_t n2 = n1; tmp = n1;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[u]; }
        if (n2 == full) qks.push_back(cur);
        uint32_t rem = avail;
        while (rem) {
            int u = __builtin_ctz(rem);
            rem &= rem - 1;
            if (u < idx) continue;
            dfs(u + 1, cur | (1u << u), rem & ~sym[u]);
        }
    };
    dfs(0, 0, full);
    return qks;
}

double solve_lp_max_min(const vector<vector<double>>& A) {
    int m = A.size();
    if (m == 0) return 1.0;
    int k = A[0].size();
    if (k == 0) return -1e9;
    int rows = k, cols = m;
    vector<vector<double>> T(rows + 1, vector<double>(cols + 1, 0.0));
    for (int j = 0; j < k; ++j) {
        for (int i = 0; i < m; ++i) T[j][i] = A[i][j] + 2.0;
        T[j][cols] = 1.0;
    }
    for (int i = 0; i < m; ++i) T[rows][i] = -1.0;
    T[rows][cols] = 0.0;

    const double EPS = 1e-11;
    for (int iter = 0; iter < 5000; ++iter) {
        int col = -1;
        double best = -EPS;
        for (int i = 0; i < cols; ++i) {
            if (T[rows][i] < best) { best = T[rows][i]; col = i; }
        }
        if (col == -1) break;
        int row = -1;
        double min_ratio = 1e100;
        for (int j = 0; j < rows; ++j) {
            if (T[j][col] > EPS) {
                double ratio = T[j][cols] / T[j][col];
                if (ratio < min_ratio - EPS) { min_ratio = ratio; row = j; }
            }
        }
        if (row == -1) return -1e9;
        double piv = T[row][col];
        for (int i = 0; i <= cols; ++i) T[row][i] /= piv;
        for (int j = 0; j <= rows; ++j) {
            if (j == row) continue;
            double f = T[j][col];
            if (fabs(f) < 1e-14) continue;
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
        uint32_t q = qks[j];
        uint32_t n1 = q, tmp = q;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n1 |= D.out[u]; }
        for (int v = 0; v < n; ++v) {
            A[v][j] = ((n1 >> v) & 1u) ? 1.0 : 0.0;
            A[n + v][j] = ((q >> v) & 1u) ? 0.0 : 1.0;
        }
    }
    return solve_lp_max_min(A);
}

double disjpairs_val(const Digraph& D, const vector<uint32_t>& qks) {
    int n = D.n, k = qks.size();
    vector<uint32_t> n1(k, 0);
    for (int j = 0; j < k; ++j) {
        uint32_t q = qks[j], s = q, tmp = q;
        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; s |= D.out[u]; }
        n1[j] = s;
    }
    vector<pair<int,int>> pairs;
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if ((qks[i] & qks[j]) == 0) pairs.push_back({i, j});
    if (pairs.empty()) return 0.0;
    int m = pairs.size();
    vector<vector<double>> A(n, vector<double>(m, 0.0));
    for (int p = 0; p < m; ++p) {
        uint32_t s1 = n1[pairs[p].first], s2 = n1[pairs[p].second];
        for (int v = 0; v < n; ++v) {
            A[v][p] = 0.5 * (((s1 >> v) & 1u) + ((s2 >> v) & 1u));
        }
    }
    return solve_lp_max_min(A);
}

mt19937 rng(20261204);

struct UndirCograph {
    int n;
    vector<pair<int,int>> edges;
    vector<vector<int>> cocomps;
};

UndirCograph gen_undir_cograph(int n) {
    UndirCograph G; G.n = n;
    vector<vector<int>> adj(n, vector<int>(n, 0));
    function<void(vector<int>, int)> build = [&](vector<int> vs, int type) {
        int m = vs.size();
        if (m <= 1) return;
        int parts = 2;
        if (m >= 4 && (rng() % 3 == 0)) parts = 3;
        if (m >= 6 && (rng() % 4 == 0)) parts = 4;
        vector<vector<int>> groups(parts);
        for (int i = 0; i < parts; ++i) groups[i].push_back(vs[i]);
        for (int i = parts; i < m; ++i) groups[rng() % parts].push_back(vs[i]);
        for (auto& g : groups) build(g, 1 - type);
        if (type == 1) {
            for (int a = 0; a < parts; ++a)
                for (int b = a + 1; b < parts; ++b)
                    for (int u : groups[a])
                        for (int v : groups[b])
                            adj[u][v] = adj[v][u] = 1;
        }
    };
    vector<int> vs(n); iota(vs.begin(), vs.end(), 0);
    build(vs, 1);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (adj[i][j]) G.edges.push_back({i, j});
    vector<int> vis(n, 0);
    for (int i = 0; i < n; ++i) {
        if (vis[i]) continue;
        vector<int> comp;
        queue<int> q; q.push(i); vis[i] = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop(); comp.push_back(u);
            for (int v = 0; v < n; ++v)
                if (!vis[v] && v != u && !adj[u][v]) { vis[v] = 1; q.push(v); }
        }
        G.cocomps.push_back(comp);
    }
    return G;
}

Digraph orient_cograph(const UndirCograph& G, const vector<int>& dirs) {
    Digraph D(G.n);
    for (size_t i = 0; i < G.edges.size(); ++i) {
        int u = G.edges[i].first, v = G.edges[i].second;
        if (dirs[i] == 0) D.add_arc(u, v);
        else if (dirs[i] == 1) D.add_arc(v, u);
        else { D.add_arc(u, v); D.add_arc(v, u); }
    }
    return D;
}

int main() {
    cout << "=== TEST 1: Aggressive SA for Disjoint-Pair StrongSim on Depth>=3 SC Cographs (n=6..11) ===\n";
    int total_evals = 0, dp_fails = 0, strong_fails = 0;
    double global_min_dp = 1e9, global_min_strong = 1e9;
    int exact_half_dp = 0;
    for (int skel = 0; skel < 200; ++skel) {
        int n = 6 + (skel % 6);
        bool allow_dig = (skel % 3 == 0);
        UndirCograph G = gen_undir_cograph(n);
        bool has_nonindep = false;
        for (auto& comp : G.cocomps) {
            for (auto& e : G.edges) {
                bool in1 = false, in2 = false;
                for (int x : comp) { if (x == e.first) in1 = true; if (x == e.second) in2 = true; }
                if (in1 && in2) has_nonindep = true;
            }
        }
        if (!has_nonindep) continue;
        int m = G.edges.size();
        vector<int> dirs(m);
        Digraph D(n);
        bool found_sc = false;
        for (int tries = 0; tries < 50; ++tries) {
            for (int i = 0; i < m; ++i) dirs[i] = rng() % (allow_dig ? 3 : 2);
            D = orient_cograph(G, dirs);
            if (D.is_sc()) { found_sc = true; break; }
        }
        if (!found_sc) continue;
        auto qks = enumerate_qks(D);
        double cur = disjpairs_val(D, qks);
        total_evals++;
        if (cur < global_min_dp) global_min_dp = cur;
        if (cur < 0.5 - 1e-6) dp_fails++;
        for (int step = 0; step < 80; ++step) {
            int idx = rng() % m;
            int old_d = dirs[idx];
            int new_d = (old_d + 1 + (rng() % (allow_dig ? 2 : 1))) % (allow_dig ? 3 : 2);
            dirs[idx] = new_d;
            Digraph D2 = orient_cograph(G, dirs);
            if (!D2.is_sc()) { dirs[idx] = old_d; continue; }
            auto qks2 = enumerate_qks(D2);
            double nxt = disjpairs_val(D2, qks2);
            total_evals++;
            if (nxt < global_min_dp) global_min_dp = nxt;
            if (nxt < 0.5 - 1e-6) {
                dp_fails++;
                cout << "FOUND DP FAIL! n=" << n << " val=" << nxt << "\n";
            }
            if (fabs(nxt - 0.5) < 1e-6) exact_half_dp++;
            double temp = 0.05 * (1.0 - step / 80.0) + 0.002;
            if (nxt <= cur + 1e-9 || (uniform_real_distribution<double>(0,1)(rng) < exp((cur - nxt) / temp))) {
                cur = nxt; D = D2; qks = qks2;
            } else {
                dirs[idx] = old_d;
            }
        }
        double sv = strongsim_val(D, qks);
        if (sv < global_min_strong) global_min_strong = sv;
        if (sv < 0.5 - 1e-6) strong_fails++;
    }
    cout << "SA total_evals=" << total_evals << ", dp_fails=" << dp_fails
         << " (min_dp=" << global_min_dp << ", hits_at_0.5=" << exact_half_dp
         << "), strong_fails=" << strong_fails << " (min_strong=" << global_min_strong << ")\n";

    cout << "\n=== TEST 2: Analyze L_canon vs L_maxind vs Full Q(C) on Depth-3 SC Cographs (n=6..8) ===\n";
    int tested_c = 0, lcanon_fail = 0, lmaxind_fail = 0;
    bool printed_ex = false;
    for (int trial = 0; trial < 3000 && tested_c < 400; ++trial) {
        int n = 6 + (trial % 3);
        UndirCograph G = gen_undir_cograph(n);
        bool has_nonindep = false;
        for (auto& comp : G.cocomps) {
            for (auto& e : G.edges) {
                bool in1 = false, in2 = false;
                for (int x : comp) { if (x == e.first) in1 = true; if (x == e.second) in2 = true; }
                if (in1 && in2) has_nonindep = true;
            }
        }
        if (!has_nonindep) continue;
        vector<int> dirs(G.edges.size());
        for (size_t i = 0; i < G.edges.size(); ++i) dirs[i] = rng() % 2;
        Digraph D = orient_cograph(G, dirs);
        if (!D.is_sc()) continue;
        tested_c++;

        uint32_t full = (1u << n) - 1;
        auto all_qks = enumerate_qks(D);
        unordered_set<uint32_t> qk_set(all_qks.begin(), all_qks.end());

        unordered_set<uint32_t> Lcanon;
        for (auto& comp : G.cocomps) {
            uint32_t cmask = 0;
            for (int x : comp) cmask |= (1u << x);
            vector<int> o2n, n2o;
            Digraph Hi = D.induced(cmask, o2n, n2o);
            auto hi_qks = enumerate_qks(Hi);
            for (uint32_t qh : hi_qks) {
                uint32_t q = 0;
                for (int j = 0; j < Hi.n; ++j) if ((qh >> j) & 1u) q |= (1u << n2o[j]);
                if (qk_set.count(q)) {
                    Lcanon.insert(q);
                } else {
                    uint32_t s1 = q, tmp = q;
                    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; s1 |= (D.out[u] & cmask); }
                    uint32_t n2 = s1; tmp = s1;
                    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; n2 |= D.out[u]; }
                    uint32_t umask = (~n2) & full;
                    if (umask == 0) { Lcanon.insert(q); continue; }
                    vector<int> uo2n, un2o;
                    Digraph HU = D.induced(umask, uo2n, un2o);
                    auto uqks = enumerate_qks(HU);
                    for (uint32_t qu : uqks) {
                        uint32_t q2 = 0;
                        for (int j = 0; j < HU.n; ++j) if ((qu >> j) & 1u) q2 |= (1u << un2o[j]);
                        if (qk_set.count(q2)) Lcanon.insert(q2);
                    }
                }
            }
        }
        vector<uint32_t> v_lcanon(Lcanon.begin(), Lcanon.end());
        double vc = strongsim_val(D, v_lcanon);
        if (vc < 0.5 - 1e-6) {
            lcanon_fail++;
            if (!printed_ex && n <= 7) {
                printed_ex = true;
                cout << "Example L_canon fail (n=" << n << ", L_canon=" << vc
                     << ", full=" << strongsim_val(D, all_qks) << "):\n  cocomps:";
                for (auto& c : G.cocomps) {
                    cout << " {";
                    for (int x : c) cout << x << ",";
                    cout << "}";
                }
                cout << "\n  all_qks=" << all_qks.size() << ", L_canon=" << v_lcanon.size() << "\n";
            }
        }

        vector<uint32_t> v_maxind;
        vector<uint32_t> sym(n, 0);
        for (int i = 0; i < n; ++i) sym[i] = D.out[i] | D.in[i] | (1u << i);
        for (uint32_t q : all_qks) {
            uint32_t cov = 0, tmp = q;
            while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov |= sym[u]; }
            if (cov == full) v_maxind.push_back(q);
        }
        if (strongsim_val(D, v_maxind) < 0.5 - 1e-6) lmaxind_fail++;
    }
    cout << "Tested=" << tested_c << ", L_canon_fail=" << lcanon_fail
         << ", L_maxind_fail=" << lmaxind_fail << "\n";
    return 0;
}
