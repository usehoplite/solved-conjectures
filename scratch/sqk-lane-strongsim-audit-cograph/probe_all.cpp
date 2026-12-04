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
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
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
};

static vector<uint32_t> enumerate_qks(const Digraph& D) {
    int n = D.n;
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

mt19937 rng(42);
Digraph gen_random_cograph(int n, bool allow_digons, bool force_join_root) {
    Digraph D(n);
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
                        for (int v : groups[b]) {
                            int r = rng() % (allow_digons ? 3 : 2);
                            if (r == 0) D.add_arc(u, v);
                            else if (r == 1) D.add_arc(v, u);
                            else { D.add_arc(u, v); D.add_arc(v, u); }
                        }
        }
    };
    vector<int> vs(n); iota(vs.begin(), vs.end(), 0);
    build(vs, force_join_root ? 1 : (rng() % 2));
    return D;
}

vector<vector<int>> get_cocomponents(const Digraph& D) {
    int n = D.n;
    vector<int> vis(n, 0);
    vector<vector<int>> comps;
    for (int i = 0; i < n; ++i) {
        if (vis[i]) continue;
        vector<int> comp;
        queue<int> q; q.push(i); vis[i] = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            comp.push_back(u);
            for (int v = 0; v < n; ++v) {
                if (!vis[v] && v != u && !D.has_arc(u, v) && !D.has_arc(v, u)) {
                    vis[v] = 1; q.push(v);
                }
            }
        }
        comps.push_back(comp);
    }
    return comps;
}

int main() {
    cout << "=== PROBE 1: SC Cographs (Depth >= 3, n = 6..11) ===\n";
    int total_sc = 0, depth3_plus = 0;
    int dp_fail = 0, strong_fail = 0;
    double min_dp = 1e9, min_strong = 1e9;
    int max_qks_seen = 0;
    int s_sf_count = 0, s_has_source = 0;
    int s_source_is_indep = 0, s_source_nonindep = 0;
    int s_source_dom_all = 0;
    int nonindep_src_zero_qks = 0;

    for (int trial = 0; trial < 15000; ++trial) {
        int n = 6 + (trial % 6);
        bool dig = (trial % 4 == 0);
        Digraph D = gen_random_cograph(n, dig, true);
        if (!D.is_sc()) continue;
        auto comps = get_cocomponents(D);
        if (comps.size() < 2) continue;
        bool has_nonindep = false;
        for (auto& comp : comps) {
            for (int u : comp) for (int v : comp) if (D.has_arc(u, v)) has_nonindep = true;
        }
        total_sc++;
        if (!has_nonindep) continue;
        depth3_plus++;

        int k = comps.size();
        Digraph S(k);
        for (int i = 0; i < k; ++i) {
            uint32_t out_i = 0;
            for (int u : comps[i]) out_i |= D.out[u];
            for (int j = 0; j < k; ++j) {
                if (i == j) continue;
                bool cov = true;
                for (int v : comps[j]) if (!((out_i >> v) & 1u)) { cov = false; break; }
                if (cov) S.add_arc(i, j);
            }
        }
        int src = -1, src_cnt = 0;
        for (int i = 0; i < k; ++i) if (S.in[i] == 0) { src = i; src_cnt++; }
        bool src_nonindep = false;
        if (src_cnt == 0) s_sf_count++;
        else {
            s_has_source++;
            bool indep = true;
            for (int u : comps[src]) for (int v : comps[src]) if (D.has_arc(u, v)) indep = false;
            if (indep) s_source_is_indep++;
            else { s_source_nonindep++; src_nonindep = true; }
            if (__builtin_popcount(S.out[src]) == k - 1) s_source_dom_all++;
        }

        if (depth3_plus <= 1200) {
            auto qks = enumerate_qks(D);
            max_qks_seen = max(max_qks_seen, (int)qks.size());
            double sv = strongsim_val(D, qks);
            double dv = disjpairs_val(D, qks);
            min_strong = min(min_strong, sv);
            min_dp = min(min_dp, dv);
            if (sv < 0.5 - 1e-6) strong_fail++;
            if (dv < 0.5 - 1e-6) dp_fail++;
            if (src_nonindep) {
                uint32_t mask_s = 0;
                for (int u : comps[src]) mask_s |= (1u << u);
                int cnt_in_s = 0;
                for (uint32_t q : qks) if ((q & ~mask_s) == 0 && q != 0) cnt_in_s++;
                if (cnt_in_s == 0) nonindep_src_zero_qks++;
            }
        }
    }
    cout << "Total SC cographs: " << total_sc << ", depth>=3: " << depth3_plus << "\n";
    cout << "Quotient S (H_j <= N+(H_i)): source-free=" << s_sf_count
         << ", unique-source=" << s_has_source
         << " (indep=" << s_source_is_indep << ", nonindep=" << s_source_nonindep
         << ", dom_all=" << s_source_dom_all << ")\n";
    cout << "On first 1200 depth>=3: strong_fail=" << strong_fail << " (min=" << min_strong
         << "), dp_fail=" << dp_fail << " (min=" << min_dp << "), max_qks=" << max_qks_seen
         << ", nonindep_src_zero_qks=" << nonindep_src_zero_qks << "\n";

    cout << "\n=== PROBE 2: Arc-Deletion Generalizations for StrongSim(D) ===\n";
    int tested_arcs = 0, thm11_hits = 0, other_drop_v = 0, other_drop_u = 0;
    for (int trial = 0; trial < 300; ++trial) {
        int n = 6 + (trial % 3);
        Digraph D(n);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                int r = rng() % 5;
                if (r == 0) D.add_arc(i, j);
                else if (r == 1) D.add_arc(j, i);
            }
        if (!D.is_sc()) continue;
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if (!D.has_arc(u, v)) continue;
                if (__builtin_popcount(D.in[v]) < 2) continue;
                tested_arcs++;
                bool cond11 = ((D.out[v] & ~(D.out[u] | (1u << u))) == 0);
                if (cond11) { thm11_hits++; continue; }
                Digraph Dp = D;
                Dp.out[u] &= ~(1u << v);
                Dp.in[v] &= ~(1u << u);
                auto qks = enumerate_qks(Dp);
                bool ok_v = true, ok_u = true;
                for (uint32_t q : qks) {
                    if (((q >> u) & 1u) && ((q >> v) & 1u)) {
                        uint32_t n1p = q, tmp = q;
                        while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; n1p |= Dp.out[x]; }
                        uint32_t qv = q & ~(1u << v);
                        uint32_t n1v = qv; tmp = qv;
                        while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; n1v |= D.out[x]; }
                        if ((n1p & ~n1v) != 0) ok_v = false;
                        uint32_t qu = q & ~(1u << u);
                        uint32_t n1u = qu; tmp = qu;
                        while (tmp) { int x = __builtin_ctz(tmp); tmp &= tmp - 1; n1u |= D.out[x]; }
                        if ((n1p & ~n1u) != 0) ok_u = false;
                    }
                }
                if (ok_v) other_drop_v++;
                if (ok_u) other_drop_u++;
            }
        }
    }
    cout << "tested_arcs=" << tested_arcs << ", thm11_hits=" << thm11_hits
         << ", other_drop_v=" << other_drop_v << ", other_drop_u=" << other_drop_u << "\n";
    return 0;
}
