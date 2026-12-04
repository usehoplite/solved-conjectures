#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> G;
    vector<int> level, ptr;
    Dinic(int n) : N(n), G(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        G[u].push_back({v, (int)G[v].size(), cap});
        G[v].push_back({u, (int)G[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : G[u]) if (e.cap > 0 && level[e.to] < 0) {
                level[e.to] = level[u] + 1;
                q.push(e.to);
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)G[u].size(); ++cid) {
            auto &e = G[u][cid];
            if (level[e.to] != level[u] + 1 || e.cap == 0) continue;
            long long tr = dfs(e.to, t, min(pushed, e.cap));
            if (tr == 0) continue;
            e.cap -= tr;
            G[e.to][e.rev].cap += tr;
            return tr;
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, (1LL << 60))) flow += pushed;
        }
        return flow;
    }
    vector<bool> reachable_from(int s) {
        vector<bool> vis(N, false);
        queue<int> q;
        vis[s] = true; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : G[u]) if (e.cap > 0 && !vis[e.to]) {
                vis[e.to] = true; q.push(e.to);
            }
        }
        return vis;
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out, in, und;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0), und(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        und[u] |= (1u << v); und[v] |= (1u << u);
    }
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) out[u] |= (1u << v), in[v] |= (1u << u);
        else out[u] &= ~(1u << v), in[v] &= ~(1u << u);
        if (((out[u] >> v) & 1u) || ((out[v] >> u) & 1u)) {
            und[u] |= (1u << v); und[v] |= (1u << u);
        } else {
            und[u] &= ~(1u << v); und[v] &= ~(1u << u);
        }
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S, x = S;
        while (x) { int u = __builtin_ctz(x); res |= out[u]; x &= x - 1; }
        return res;
    }
    uint32_t dist2_out(uint32_t S) const { return closed_out(closed_out(S)); }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_qk(uint32_t Q) const {
        uint32_t x = Q;
        while (x) { int u = __builtin_ctz(x); x &= x - 1; if (out[u] & Q) return false; }
        return dist2_out(Q) == ((1u << n) - 1);
    }
};

// Chvatal-Lovasz QK on induced subgraph mask
uint32_t cl_qk_sub(const Digraph &H, uint32_t mask) {
    if (!mask) return 0;
    int v = __builtin_ctz(mask);
    uint32_t next_mask = mask & ~(H.out[v] | (1u << v));
    uint32_t Qp = cl_qk_sub(H, next_mask);
    if (H.in[v] & Qp) return Qp;
    return Qp | (1u << v);
}

// Find an out-kernel of H[mask] (for bipartite/acyclic/OKP mask)
bool find_out_kernel_rec(const Digraph &H, uint32_t mask, uint32_t cur, uint32_t avail, uint32_t cov, uint32_t &ans) {
    if ((cov & mask) == mask) { ans = cur; return true; }
    uint32_t rem = mask & ~cov;
    if (((cov | H.closed_out(avail)) & mask) != mask) return false;
    int best_cnt = 100; uint32_t best_cand = 0;
    uint32_t x = rem;
    while (x) {
        int v = __builtin_ctz(x); x &= x - 1;
        uint32_t c = (H.in[v] | (1u << v)) & avail;
        int cnt = __builtin_popcount(c);
        if (cnt < best_cnt) { best_cnt = cnt; best_cand = c; }
    }
    if (best_cnt == 0) return false;
    uint32_t a2 = avail, z = best_cand;
    while (z) {
        int u = __builtin_ctz(z); z &= z - 1;
        a2 &= ~(1u << u);
        if (find_out_kernel_rec(H, mask, cur | (1u << u), a2 & ~H.und[u], cov | H.out[u] | (1u << u), ans))
            return true;
    }
    return false;
}

uint32_t find_out_kernel(const Digraph &H, uint32_t mask) {
    uint32_t ans = 0;
    bool ok = find_out_kernel_rec(H, mask, 0, mask, 0, ans);
    assert(ok);
    return ans;
}

long long weighted_hall_deficit(const Digraph &H, const vector<long long> &m, uint32_t Q) {
    uint32_t cov = H.closed_out(Q);
    uint32_t all = (1u << H.n) - 1;
    uint32_t unc = all & ~cov;
    long long m_unc = 0;
    for (int u = 0; u < H.n; ++u) if ((unc >> u) & 1u) m_unc += m[u];
    if (m_unc == 0) return 0;
    int s = H.n, t = H.n + 1;
    Dinic dinic(H.n + 2);
    const long long INF = (1LL << 50);
    for (int u = 0; u < H.n; ++u) {
        if (((unc >> u) & 1u) && m[u] > 0) {
            dinic.add_edge(s, u, m[u]);
            uint32_t nb = H.und[u] & cov;
            while (nb) {
                int c = __builtin_ctz(nb); nb &= nb - 1;
                if (m[c] > 0) dinic.add_edge(u, c, INF);
            }
        }
        if (((cov >> u) & 1u) && m[u] > 0) dinic.add_edge(u, t, m[u]);
    }
    return m_unc - dinic.max_flow(s, t);
}

// Constructive 2-KP Weighted-Hall-WLQK proof
uint32_t construct_2kp_wh_qk(const Digraph &H, const vector<long long> &m, uint32_t A1, uint32_t A2) {
    int s = H.n, t = H.n + 1;
    Dinic dinic(H.n + 2);
    const long long INF = (1LL << 50);
    for (int u = 0; u < H.n; ++u) {
        if ((A1 >> u) & 1u) {
            if (m[u] > 0) dinic.add_edge(s, u, m[u]);
            uint32_t nb = H.und[u] & A2;
            while (nb) { int v = __builtin_ctz(nb); nb &= nb - 1; dinic.add_edge(u, v, INF); }
        } else if ((A2 >> u) & 1u) {
            if (m[u] > 0) dinic.add_edge(u, t, m[u]);
        }
    }
    dinic.max_flow(s, t);
    auto vis = dinic.reachable_from(s);
    uint32_t S = 0, T = 0;
    for (int u = 0; u < H.n; ++u) {
        if (((A1 >> u) & 1u) && vis[u]) S |= (1u << u);
        if (((A2 >> u) & 1u) && vis[u]) T |= (1u << u);
    }
    uint32_t C = S | (A2 & ~T);
    uint32_t all = (1u << H.n) - 1;
    uint32_t W = all & ~H.closed_out(C);
    uint32_t QW = cl_qk_sub(H, W);
    uint32_t C_rem = C & ~H.closed_out(QW);
    uint32_t Kp = find_out_kernel(H, C_rem);
    return QW | Kp;
}

void enum_qks_rec(const Digraph &H, uint32_t cur, uint32_t avail, uint32_t covered2,
                  vector<uint32_t> &qks, int cap) {
    if ((int)qks.size() >= cap) return;
    uint32_t all = (1u << H.n) - 1;
    if (covered2 == all) qks.push_back(cur);
    uint32_t rem_uncov = all & ~covered2;
    if (rem_uncov) {
        if ((covered2 | H.dist2_out(avail)) != all) return;
        int best_cnt = 100; uint32_t best_mask = 0;
        uint32_t x = rem_uncov;
        while (x) {
            int v = __builtin_ctz(x); x &= x - 1;
            uint32_t in2 = H.in[v] | (1u << v);
            uint32_t y = H.in[v];
            while (y) { int w = __builtin_ctz(y); y &= y - 1; in2 |= H.in[w]; }
            uint32_t m = in2 & avail;
            int cnt = __builtin_popcount(m);
            if (cnt < best_cnt) { best_cnt = cnt; best_mask = m; }
        }
        if (best_cnt == 0) return;
        uint32_t avail2 = avail, z = best_mask;
        while (z) {
            int u = __builtin_ctz(z); z &= z - 1;
            avail2 &= ~(1u << u);
            enum_qks_rec(H, cur | (1u << u), avail2 & ~H.und[u],
                         covered2 | H.dist2_out(1u << u), qks, cap);
            if ((int)qks.size() >= cap) return;
        }
        return;
    }
    uint32_t cand = avail;
    while (cand) {
        int u = __builtin_ctz(cand); cand &= cand - 1;
        avail &= ~(1u << u);
        enum_qks_rec(H, cur | (1u << u), avail & ~H.und[u],
                     covered2 | H.dist2_out(1u << u), qks, cap);
        if ((int)qks.size() >= cap) return;
    }
}

vector<uint32_t> get_all_qks(const Digraph &H, int cap = 20000) {
    vector<uint32_t> qks;
    enum_qks_rec(H, 0, (1u << H.n) - 1, 0, qks, cap);
    return qks;
}

// Hd3 deficit for Q in D (bipartite matching Q to V\Q with dist_U <= 3)
int hd3_deficit(const Digraph &D, uint32_t Q) {
    int qsz = __builtin_popcount(Q);
    // Compute dist <= 3 in U(D) from each q in Q
    int s = D.n, t = D.n + 1;
    Dinic dinic(D.n + 2);
    uint32_t VmQ = ((1u << D.n) - 1) & ~Q;
    for (int v = 0; v < D.n; ++v) if ((VmQ >> v) & 1u) dinic.add_edge(v, t, 1);
    for (int q = 0; q < D.n; ++q) {
        if (!((Q >> q) & 1u)) continue;
        dinic.add_edge(s, q, 1);
        uint32_t d1 = D.und[q];
        uint32_t d2 = d1, x = d1;
        while (x) { int u = __builtin_ctz(x); x &= x - 1; d2 |= D.und[u]; }
        uint32_t d3 = d2; x = d2;
        while (x) { int u = __builtin_ctz(x); x &= x - 1; d3 |= D.und[u]; }
        uint32_t reach = d3 & VmQ;
        while (reach) {
            int v = __builtin_ctz(reach); reach &= reach - 1;
            dinic.add_edge(q, v, 1);
        }
    }
    return qsz - (int)dinic.max_flow(s, t);
}

// Check if D is unblocked (every v has a local in-king: every v has u in N^-[v] reaching N^-[v] in <=2?
// Wait: let's check exact definition of unblocked:
// In SQK literature (Koster-van der Zanden / Bang-Jensen / Lane 56):
// "u is a local in-king of v" = u in N^-(v) such that N^-(v) <= N^+_D[u] U N^+_D(N^+_D(u))?
// Wait: an unblocked digraph has NO vertex blocked by its in-neighborhood, or equivalently every vertex v
// has a 2-king in D[N^-[v]] (which is always true for tournaments, and for unblocked digraphs: no vertex v has...)
// Actually, in Lane 56: u is a local in-king for v if u in N^-[v] and every w in N^-[v] has dist_D(u, w) <= 2!
// Wait: in a source-free digraph, "unblocked" (standard definition: every vertex v is NOT blocked, i.e.,
// there is no v with N^-(v) having... wait: let's test the stronger condition: every v has a local in-king in N^-(v)!)
bool is_local_in_king_covered(const Digraph &D) {
    for (int v = 0; v < D.n; ++v) {
        uint32_t inv = D.in[v];
        if (!inv) return false;
        bool has_lik = false;
        uint32_t x = inv;
        while (x) {
            int u = __builtin_ctz(x); x &= x - 1;
            if ((inv & ~D.dist2_out(1u << u)) == 0) { has_lik = true; break; }
        }
        if (!has_lik) return false;
    }
    return true;
}

// Generate random cograph
Digraph gen_cograph(int n, mt19937_64 &rng, bool allow_digons = true) {
    if (n == 1) return Digraph(1);
    int k = 1 + (rng() % (n - 1));
    Digraph A = gen_cograph(k, rng, allow_digons);
    Digraph B = gen_cograph(n - k, rng, allow_digons);
    Digraph H(n);
    for (int u = 0; u < k; ++u)
        for (int v = 0; v < k; ++v)
            if ((A.out[u] >> v) & 1u) H.add_arc(u, v);
    for (int u = 0; u < n - k; ++u)
        for (int v = 0; v < n - k; ++v)
            if ((B.out[u] >> v) & 1u) H.add_arc(u + k, v + k);
    if (rng() & 1) { // complete join
        for (int u = 0; u < k; ++u)
            for (int v = k; v < n; ++v) {
                int r = rng() % (allow_digons ? 3 : 2);
                if (r == 0) H.add_arc(u, v);
                else if (r == 1) H.add_arc(v, u);
                else { H.add_arc(u, v); H.add_arc(v, u); }
            }
    }
    return H;
}

int main() {
    mt19937_64 rng(202612042ULL);

    // 1. Verify our constructive 2-KP Max-Flow Weighted-Hall-WLQK theorem on 2,000 random 2-KP digraphs!
    int tested_2kp = 0, fail_2kp = 0, nonokp_2kp = 0;
    for (int t = 0; t < 2000; ++t) {
        int n = 6 + (rng() % 11); // n = 6..16
        Digraph H(n);
        // Build 4-colorable (2-KP: A1 = col 0,1 bipartite; A2 = col 2,3 bipartite) or 2-acyclic
        uint32_t A1 = 0, A2 = 0;
        vector<int> col(n);
        bool mode_2acyc = (t % 2 == 0);
        for (int i = 0; i < n; ++i) {
            if (mode_2acyc) {
                col[i] = rng() % 2;
                if (col[i] == 0) A1 |= (1u << i); else A2 |= (1u << i);
            } else {
                col[i] = rng() % 4;
                if (col[i] < 2) A1 |= (1u << i); else A2 |= (1u << i);
            }
        }
        double p = 0.2 + 0.5 * ((t % 5) / 4.0);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if ((double)(rng() % 1000) / 1000.0 >= p) continue;
                if (mode_2acyc && col[u] == col[v]) {
                    // acyclic inside A1 and A2: only u -> v
                    H.add_arc(u, v);
                } else if (!mode_2acyc && col[u] == col[v]) {
                    continue; // independent color class
                } else {
                    int r = rng() % 3;
                    if (r == 0) H.add_arc(u, v);
                    else if (r == 1) H.add_arc(v, u);
                    else { H.add_arc(u, v); H.add_arc(v, u); }
                }
            }
        }
        vector<long long> m(n);
        for (int i = 0; i < n; ++i) m[i] = (rng() % 4 == 0) ? 0 : (1 + rng() % 1000);
        uint32_t Q = construct_2kp_wh_qk(H, m, A1, A2);
        assert(H.is_qk(Q));
        long long def = weighted_hall_deficit(H, m, Q);
        tested_2kp++;
        if (def > 0) fail_2kp++;
    }
    cout << "[2-KP Constructive Proof] tested=" << tested_2kp << " fails=" << fail_2kp << "\n" << flush;

    // 2. Test Cographs for Weighted-Hall-WLQK (n = 5..13)
    int cog_tested = 0, cog_nonokp = 0, cog_fail = 0, cog_min_pass = 1e9;
    for (int t = 0; t < 1500; ++t) {
        int n = 5 + (rng() % 9);
        Digraph H = gen_cograph(n, rng, true);
        auto qks = get_all_qks(H, 5000);
        if (qks.empty() || (int)qks.size() >= 5000) continue;
        vector<long long> m(n);
        for (int i = 0; i < n; ++i) m[i] = (rng() % 4 == 0) ? 0 : (1 + rng() % 500);
        uint32_t supp = 0; for (int i = 0; i < n; ++i) if (m[i] > 0) supp |= (1u << i);
        if (!supp) continue;
        int pass = 0, dom1 = 0;
        for (uint32_t Q : qks) {
            if ((supp & ~H.closed_out(Q)) == 0) dom1++;
            if (weighted_hall_deficit(H, m, Q) == 0) pass++;
        }
        cog_tested++;
        if (dom1 == 0) { cog_nonokp++; cog_min_pass = min(cog_min_pass, pass); }
        if (pass == 0) { cog_fail++; cout << "COGRAPH CE!\n"; break; }
    }
    cout << "[Cographs Weighted-Hall-WLQK] tested=" << cog_tested
         << " strict_nonOKP=" << cog_nonokp << " min_pass(dom1=0)=" << cog_min_pass
         << " fails=" << cog_fail << "\n" << flush;

    // 3. Test Hd3_any and Hd3_allmin on 2-KP source-free digraphs (n = 8..16, sparse/high-diameter!)
    int hd3_2kp_tested = 0, hd3_2kp_any_fail = 0, hd3_2kp_allmin_fail = 0;
    for (int t = 0; t < 1500; ++t) {
        int n = 8 + (rng() % 9);
        Digraph D(n);
        vector<int> col(n);
        for (int i = 0; i < n; ++i) col[i] = i % 4;
        // Build a sparse high-diameter 4-colorable source-free digraph (path/ring backbone + sparse chords)
        for (int i = 0; i < n; ++i) {
            int nxt = (i + 1) % n;
            if (col[i] != col[nxt]) D.add_arc(i, nxt);
        }
        double p = 0.05 + 0.15 * ((t % 4) / 3.0);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) {
                if (col[u] == col[v]) continue;
                if ((double)(rng() % 1000) / 1000.0 >= p) continue;
                // prefer local edges for higher diameter
                if (abs(u - v) > 4 && (rng() % 4 != 0)) continue;
                if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
            }
        if (!D.is_source_free()) continue;
        auto qks = get_all_qks(D, 10000);
        if (qks.empty() || (int)qks.size() >= 10000) continue;
        int min_sz = 100;
        for (uint32_t Q : qks) min_sz = min(min_sz, __builtin_popcount(Q));
        bool any_pass = false, allmin_pass = true;
        for (uint32_t Q : qks) {
            int def = hd3_deficit(D, Q);
            if (def == 0) any_pass = true;
            if (__builtin_popcount(Q) == min_sz && def > 0) allmin_pass = false;
        }
        hd3_2kp_tested++;
        if (!any_pass) { hd3_2kp_any_fail++; cout << "2-KP Hd3_any CE at n=" << n << "!\n"; break; }
        if (!allmin_pass) hd3_2kp_allmin_fail++;
    }
    cout << "[2-KP High-Diam Hd3] tested=" << hd3_2kp_tested
         << " Hd3_any_fails=" << hd3_2kp_any_fail
         << " Hd3_allmin_fails=" << hd3_2kp_allmin_fail << "\n" << flush;

    // 4. Test Hd3_any and Hd3_allmin on Local-In-King-Covered (unblocked) digraphs (n = 7..14)
    int unb_tested = 0, unb_any_fail = 0, unb_allmin_fail = 0, unb_wh_fail = 0;
    for (int t = 0; t < 20000 && unb_tested < 800; ++t) {
        int n = 7 + (rng() % 7);
        Digraph D(n);
        // Build sparse-ish digraph with high probability of local-in-king-covered:
        // e.g., union of overlapping cliques/tournaments or random p in [0.25, 0.65]
        if (t % 2 == 0) {
            // Overlapping tournaments along a chain (high diameter!)
            int pos = 0;
            while (pos < n) {
                int sz = 3 + (rng() % 3);
                int end = min(n, pos + sz);
                for (int u = pos; u < end; ++u)
                    for (int v = u + 1; v < end; ++v)
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                pos += max(1, sz - 2);
            }
        } else {
            double p = 0.35 + 0.35 * ((t % 4) / 3.0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if ((double)(rng() % 1000) / 1000.0 < p) {
                        if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u);
                    }
        }
        if (!is_local_in_king_covered(D)) continue;
        auto qks = get_all_qks(D, 10000);
        if (qks.empty() || (int)qks.size() >= 10000) continue;
        int min_sz = 100;
        for (uint32_t Q : qks) min_sz = min(min_sz, __builtin_popcount(Q));
        bool any_pass = false, allmin_pass = true;
        for (uint32_t Q : qks) {
            int def = hd3_deficit(D, Q);
            if (def == 0) any_pass = true;
            if (__builtin_popcount(Q) == min_sz && def > 0) allmin_pass = false;
        }
        // Also test Weighted-Hall-WLQK with random weights
        vector<long long> m(n);
        for (int i = 0; i < n; ++i) m[i] = (rng() % 4 == 0) ? 0 : (1 + rng() % 500);
        bool wh_pass = false;
        for (uint32_t Q : qks) if (weighted_hall_deficit(D, m, Q) == 0) { wh_pass = true; break; }
        unb_tested++;
        if (!any_pass) unb_any_fail++;
        if (!allmin_pass) unb_allmin_fail++;
        if (!wh_pass) unb_wh_fail++;
    }
    cout << "[Local-In-King-Covered] tested=" << unb_tested
         << " Hd3_any_fails=" << unb_any_fail
         << " Hd3_allmin_fails=" << unb_allmin_fail
         << " WH_WLQK_fails=" << unb_wh_fail << "\n" << flush;

    return 0;
}
