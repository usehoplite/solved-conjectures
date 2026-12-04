#include <bits/stdc++.h>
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
    int d_out(int u) const { return __builtin_popcount(out[u]); }
    int d_in(int u) const { return __builtin_popcount(in[u]); }
};

struct QK { uint32_t qmask, np_mask; int sz; };

vector<QK> enumerate_qks(const Digraph& g, int max_qks = 8000) {
    int n = g.n;
    uint32_t all = (1u << n) - 1u;
    vector<uint32_t> n2(n, 0), adj(n, 0);
    for (int v = 0; v < n; ++v) {
        uint32_t np = g.out[v] | (1u << v);
        uint32_t reach2 = np;
        uint32_t m = g.out[v];
        while (m) { int u = __builtin_ctz(m); m &= m - 1; reach2 |= g.out[u]; }
        n2[v] = reach2;
        adj[v] = g.out[v] | g.in[v] | (1u << v);
    }
    vector<uint32_t> suf_n2(n + 1, 0);
    for (int v = n - 1; v >= 0; --v) suf_n2[v] = suf_n2[v + 1] | n2[v];
    vector<QK> res;
    function<void(uint32_t, uint32_t, uint32_t, uint32_t, int)> dfs =
        [&](uint32_t qmask, uint32_t forbidden, uint32_t cov2, uint32_t np_mask, int start_v) {
        if ((int)res.size() >= max_qks) return;
        if (cov2 == all) res.push_back({qmask, np_mask, __builtin_popcount(qmask)});
        if ((cov2 | suf_n2[start_v]) != all) return;
        for (int v = start_v; v < n; ++v) {
            if ((forbidden >> v) & 1u) continue;
            dfs(qmask | (1u << v), forbidden | adj[v],
                cov2 | n2[v], np_mask | g.out[v] | (1u << v), v + 1);
        }
    };
    dfs(0, 0, 0, 0, 0);
    return res;
}

// Check T01-SQK(H, u) for ALL u in V(H) on even-order H (n = 2k):
// Does there exist a QK Q of size <= n/2 with u in N^+[Q]?
bool has_t01_sqk_all(const Digraph& g, int& fail_u) {
    int n = g.n;
    int lim = n / 2;
    uint32_t all = (1u << n) - 1u;
    vector<uint32_t> n2(n, 0), adj(n, 0);
    for (int v = 0; v < n; ++v) {
        uint32_t np = g.out[v] | (1u << v);
        uint32_t reach2 = np;
        uint32_t m = g.out[v];
        while (m) { int u = __builtin_ctz(m); m &= m - 1; reach2 |= g.out[u]; }
        n2[v] = reach2;
        adj[v] = g.out[v] | g.in[v] | (1u << v);
    }
    uint32_t covered_u = 0;
    function<void(uint32_t, uint32_t, uint32_t, uint32_t, int)> dfs =
        [&](uint32_t qmask, uint32_t forbidden, uint32_t cov2, uint32_t np_mask, int sz) {
        if (covered_u == all) return;
        if (cov2 == all) {
            covered_u |= np_mask;
            return;
        }
        if (sz >= lim) return;
        uint32_t uncov = all & ~cov2;
        int best_cnt = 1e9;
        uint32_t best_cands = 0;
        uint32_t tmp = uncov;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t cands = 0, avail = all & ~forbidden;
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                if ((n2[v] >> u) & 1u) cands |= (1u << v);
            }
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        uint32_t rem = best_cands, extra = 0;
        while (rem && covered_u != all) {
            int v = __builtin_ctz(rem); rem &= rem - 1;
            dfs(qmask | (1u << v), forbidden | adj[v] | extra,
                cov2 | n2[v], np_mask | g.out[v] | (1u << v), sz + 1);
            extra |= (1u << v);
        }
    };
    // Wait: a minimal QK of size < lim might be extended to size <= lim to cover more u in N^+!
    // So when cov2 == all and sz < lim, we can also add any non-forbidden vertex!
    function<void(uint32_t, uint32_t, uint32_t, uint32_t, int)> dfs2 =
        [&](uint32_t qmask, uint32_t forbidden, uint32_t cov2, uint32_t np_mask, int sz) {
        if (covered_u == all) return;
        if (cov2 == all) {
            covered_u |= np_mask;
            if (sz < lim) {
                uint32_t avail = all & ~forbidden;
                while (avail && covered_u != all) {
                    int v = __builtin_ctz(avail); avail &= avail - 1;
                    // Adding v gives np_mask | N^+[v]
                    covered_u |= (np_mask | g.out[v] | (1u << v));
                }
            }
            return;
        }
        if (sz >= lim) return;
        uint32_t uncov = all & ~cov2;
        int best_cnt = 1e9;
        uint32_t best_cands = 0;
        uint32_t tmp = uncov;
        while (tmp) {
            int u = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t cands = 0, avail = all & ~forbidden;
            while (avail) {
                int v = __builtin_ctz(avail); avail &= avail - 1;
                if ((n2[v] >> u) & 1u) cands |= (1u << v);
            }
            int cnt = __builtin_popcount(cands);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cands = cands; if (cnt == 1) break; }
        }
        uint32_t rem = best_cands, extra = 0;
        while (rem && covered_u != all) {
            int v = __builtin_ctz(rem); rem &= rem - 1;
            dfs2(qmask | (1u << v), forbidden | adj[v] | extra,
                 cov2 | n2[v], np_mask | g.out[v] | (1u << v), sz + 1);
            extra |= (1u << v);
        }
    };
    dfs2(0, 0, 0, 0, 0);
    if (covered_u == all) { fail_u = -1; return true; }
    fail_u = __builtin_ctz(all & ~covered_u);
    return false;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    // 1. Test ALL vertex-transitive circulants on n = 7..15 with Delta^- <= 3 for Sim(D')!
    // Wait: for a vertex-transitive digraph, Sim(D') holds iff there exists a QK Q with |Q| <= n/2 and |N^+[Q]| >= n/2!
    // (Or a convex combo of QKs where avg |Q| <= n/2 and avg |N^+[Q]| >= n/2!)
    // Check: max over Q of (|N^+[Q]|/n - |Q|/n) or check directly if any circulant fails!
    int circ_tested = 0, circ_fail = 0;
    for (int n = 7; n <= 15; ++n) {
        // All subsets S of {1..n-1} of size 2 or 3
        for (int a = 1; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                for (int c = b; c < n; ++c) {
                    Digraph g(n);
                    for (int i = 0; i < n; ++i) {
                        g.add_arc(i, (i + a) % n);
                        g.add_arc(i, (i + b) % n);
                        if (c > b) g.add_arc(i, (i + c) % n);
                    }
                    auto qks = enumerate_qks(g, 4000);
                    if ((int)qks.size() >= 4000) continue;
                    circ_tested++;
                    // For vertex-transitive: Sim holds iff convex hull of (|Q|, |N^+[Q]|) intersects {|Q| <= n/2, |N^+[Q]| >= n/2}
                    bool ok = false;
                    for (const auto& q : qks) {
                        if (2 * q.sz <= n && 2 * __builtin_popcount(q.np_mask) >= n) { ok = true; break; }
                    }
                    if (!ok) {
                        // Check pairs
                        for (size_t i = 0; i < qks.size() && !ok; ++i) {
                            for (size_t j = i + 1; j < qks.size(); ++j) {
                                double x1 = qks[i].sz - 0.5 * n, y1 = __builtin_popcount(qks[i].np_mask) - 0.5 * n;
                                double x2 = qks[j].sz - 0.5 * n, y2 = __builtin_popcount(qks[j].np_mask) - 0.5 * n;
                                if ((x1 <= 0 && x2 >= 0) || (x1 >= 0 && x2 <= 0)) {
                                    if (fabs(x2 - x1) < 1e-9) { if (y1 >= 0 || y2 >= 0) ok = true; }
                                    else {
                                        double t = -x1 / (x2 - x1);
                                        if (t >= -1e-9 && t <= 1 + 1e-9 && y1 + t * (y2 - y1) >= -1e-9) ok = true;
                                    }
                                }
                            }
                        }
                    }
                    if (!ok) {
                        circ_fail++;
                        cout << "CIRCULANT SIM FAIL: n=" << n << " S={" << a << "," << b;
                        if (c > b) cout << "," << c;
                        cout << "}\n";
                    }
                }
            }
        }
    }
    cout << "[CIRCULANTS_DELTA_IN_LE3] tested=" << circ_tested << " fails=" << circ_fail << "\n";

    // 2. Test T01-SQK(H, u) on even-order Delta^-(H) <= 3 digraphs (n = 6, 8, 10, 12, 14, oriented & digons, with & without sinks)
    mt19937_64 rng(707);
    int t01_tested = 0, t01_fail = 0;
    for (int n : {6, 8, 10, 12, 14}) {
        for (int trial = 0; trial < 400; ++trial) {
            bool ori = (trial % 2 == 0);
            Digraph g(n);
            // Random source-free Delta^- <= 3 (sinks allowed!)
            for (int v = 0; v < n; ++v) {
                int din = 1 + (rng() % 3);
                int tries = 0;
                while (g.d_in(v) < din && tries < 50) {
                    tries++;
                    int u = rng() % n;
                    if (u == v || g.has_arc(u, v)) continue;
                    if (ori && g.has_arc(v, u)) continue;
                    g.add_arc(u, v);
                }
            }
            int fu = -1;
            t01_tested++;
            if (!has_t01_sqk_all(g, fu)) {
                t01_fail++;
                if (t01_fail <= 3) {
                    cout << "T01-SQK FAIL at n=" << n << " (ori=" << ori << ") fail_u=" << fu << "\n";
                    for (int u = 0; u < n; ++u) {
                        cout << "  " << u << " (d-=" << g.d_in(u) << ", d+=" << g.d_out(u) << "):";
                        for (int v = 0; v < n; ++v) if (g.has_arc(u, v)) cout << " " << v;
                        cout << "\n";
                    }
                }
            }
        }
    }
    cout << "[T01_SQK_EVEN_DELTA_IN_LE3] tested=" << t01_tested << " fails=" << t01_fail << "\n";
    return 0;
}
