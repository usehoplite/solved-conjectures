#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{};
    u32 in[32]{};
    void clear(int N) { n = N; for (int i = 0; i < 32; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

// Check if undirected underlying graph is k-colorable (exact backtracking for n<=21)
bool is_k_colorable(const Digraph& D, int k) {
    u32 adj[32]{};
    for (int u = 0; u < D.n; ++u) adj[u] = D.out[u] | D.in[u];
    int col[32];
    fill(col, col + D.n, -1);
    function<bool(int)> dfs = [&](int idx) -> bool {
        if (idx == D.n) return true;
        // DSATUR: pick uncolored vertex with max used neighbor colors
        int bv = -1, bsat = -1, bdeg = -1;
        u32 bused = 0;
        for (int v = 0; v < D.n; ++v) {
            if (col[v] != -1) continue;
            u32 used = 0;
            u32 nb = adj[v];
            while (nb) {
                int u = __builtin_ctz(nb); nb &= nb - 1;
                if (col[u] != -1) used |= (1u << col[u]);
            }
            int sat = __builtin_popcount(used);
            int deg = __builtin_popcount(adj[v]);
            if (sat > bsat || (sat == bsat && deg > bdeg)) {
                bsat = sat; bdeg = deg; bv = v; bused = used;
            }
        }
        for (int c = 0; c < k; ++c) {
            if (!((bused >> c) & 1u)) {
                col[bv] = c;
                if (dfs(idx + 1)) return true;
                col[bv] = -1;
            }
        }
        return false;
    };
    return dfs(0);
}

struct QKEnum {
    const Digraph* D;
    u32 all_mask;
    u32 in2[32];
    vector<u32> qks, cov;
    int limit;

    void init(const Digraph& g, int lim = 100000) {
        D = &g;
        all_mask = (g.n == 32) ? ~0u : ((1u << g.n) - 1u);
        limit = lim;
        qks.clear(); cov.clear();
        for (int v = 0; v < g.n; ++v) {
            u32 m = (1u << v) | g.in[v];
            u32 t = g.in[v];
            while (t) { int u = __builtin_ctz(t); t &= t - 1; m |= g.in[u]; }
            in2[v] = m;
        }
        dfs(0, 0, 0, 0);
    }

    void dfs(u32 cur, u32 forb, u32 dom1, u32 dom2) {
        if ((int)qks.size() >= limit) return;
        if (dom2 == all_mask) {
            qks.push_back(cur);
            cov.push_back(dom1);
            u32 avail = all_mask & ~forb;
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                dfs(cur | (1u << v), forb | (1u << v) | D->out[v] | D->in[v],
                    dom1 | (1u << v) | D->out[v], all_mask);
                forb |= (1u << v);
                if ((int)qks.size() >= limit) return;
            }
            return;
        }
        u32 undom = all_mask & ~dom2;
        int best_cnt = 100;
        u32 best_cand = 0;
        u32 tmp = undom;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            u32 cand = in2[v] & ~forb;
            int cnt = __builtin_popcount(cand);
            if (cnt == 0) return;
            if (cnt < best_cnt) { best_cnt = cnt; best_cand = cand; if (cnt == 1) break; }
        }
        u32 c = best_cand;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            u32 nforb = forb | (1u << u) | D->out[u] | D->in[u];
            u32 ndom1 = dom1 | (1u << u) | D->out[u];
            u32 ndom2 = dom2 | ndom1;
            u32 added = ndom1 & ~dom1;
            while (added) { int x = __builtin_ctz(added); added &= added - 1; ndom2 |= D->out[x]; }
            dfs(cur | (1u << u), nforb, ndom1, ndom2);
            forb |= (1u << u);
            if ((int)qks.size() >= limit) return;
        }
    }
};

struct Eval {
    int num_qks, disj_cov, any_cov, max_disj_cov, max_any_cov;
    bool trunc;
};

Eval eval_graph(const Digraph& D, int lim = 30000, int cap = 5000) {
    QKEnum qe;
    qe.init(D, lim);
    int m = (int)qe.qks.size();
    u32 all_mask = (1u << D.n) - 1u;
    Eval e{m, 0, 0, -1, -1, m >= lim};
    int cm = min(m, cap);
    for (int i = 0; i < cm; ++i) {
        u32 q1 = qe.qks[i], c1 = qe.cov[i];
        int pc1 = __builtin_popcount(c1);
        if (pc1 > e.max_any_cov) e.max_any_cov = pc1;
        if (c1 == all_mask) e.any_cov++;
        for (int j = i + 1; j < cm; ++j) {
            u32 c12 = c1 | qe.cov[j];
            int pc = __builtin_popcount(c12);
            if (pc > e.max_any_cov) e.max_any_cov = pc;
            if (c12 == all_mask) e.any_cov++;
            if ((q1 & qe.qks[j]) == 0) {
                if (pc > e.max_disj_cov) e.max_disj_cov = pc;
                if (c12 == all_mask) e.disj_cov++;
            }
        }
    }
    return e;
}

int main() {
    cout << "=== CIRCULANT SWEEP (oriented, chi <= 6, n = 7..15) ===\n";
    for (int n : {7, 8, 9, 10, 11, 12, 13, 14, 15}) {
        int half = (n - 1) / 2;
        // Each step d in 1..half can be: 0 (no edge), 1 (forward +d), 2 (backward -d)
        // Total 3^half masks
        int total_masks = 1;
        for (int i = 0; i < half; ++i) total_masks *= 3;
        int checked_5 = 0, checked_6 = 0;
        int ce_5_disj = 0, ce_6_disj = 0, ce_6_any = 0;
        for (int mask = 1; mask < total_masks; ++mask) {
            Digraph D; D.clear(n);
            int tmp = mask;
            int deg = 0;
            for (int d = 1; d <= half; ++d) {
                int s = tmp % 3; tmp /= 3;
                if (s == 1) {
                    deg++;
                    for (int u = 0; u < n; ++u) D.add_arc(u, (u + d) % n);
                } else if (s == 2) {
                    deg++;
                    for (int u = 0; u < n; ++u) D.add_arc((u + d) % n, u);
                }
            }
            if (deg == 0) continue;
            // Check 6-colorable first
            if (!is_k_colorable(D, 6)) continue;
            bool c5 = is_k_colorable(D, 5);
            if (c5) checked_5++;
            else checked_6++;
            auto ev = eval_graph(D, 40000, 40000);
            if (ev.disj_cov == 0 && !ev.trunc) {
                if (c5) ce_5_disj++;
                else ce_6_disj++;
                if (ev.any_cov == 0) ce_6_any++;
                cout << "!!! CIRCULANT CE n=" << n << (c5 ? " (chi<=5)" : " (chi=6)")
                     << " mask=" << mask << " num_qks=" << ev.num_qks
                     << " disj_cov=" << ev.disj_cov << " any_cov=" << ev.any_cov
                     << " max_disj_cov=" << ev.max_disj_cov << "/" << n
                     << " max_any_cov=" << ev.max_any_cov << "/" << n << "\n";
                cout << "    steps=";
                int t2 = mask;
                for (int d = 1; d <= half; ++d) {
                    int s = t2 % 3; t2 /= 3;
                    if (s == 1) cout << "+" << d << " ";
                    else if (s == 2) cout << "-" << d << " ";
                }
                cout << "\n";
            }
        }
        cout << "n=" << n << ": checked chi<=5: " << checked_5 << " (CEs=" << ce_5_disj
             << "), chi=6: " << checked_6 << " (disj CEs=" << ce_6_disj << ", any CEs=" << ce_6_any << ")\n";
    }
    return 0;
}
