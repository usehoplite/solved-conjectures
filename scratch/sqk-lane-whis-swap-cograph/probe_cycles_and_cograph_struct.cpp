#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int n;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : n(n), g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (level[e.to] != level[u] + 1 || e.cap == 0) continue;
            long long tr = dfs(e.to, t, min(pushed, e.cap));
            if (tr == 0) continue;
            e.cap -= tr;
            g[e.to][e.rev].cap += tr;
            return tr;
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        const long long INF = (1LL << 60);
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, INF)) flow += pushed;
        }
        return flow;
    }
    vector<bool> reachable(int s) {
        vector<bool> vis(n, false);
        queue<int> q;
        vis[s] = true; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) {
                if (e.cap > 0 && !vis[e.to]) {
                    vis[e.to] = true; q.push(e.to);
                }
            }
        }
        return vis;
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out_mask, in_mask, undir_mask;
    vector<long long> w;
    Digraph(int n = 0) : n(n), out_mask(n, 0), in_mask(n, 0), undir_mask(n, 0), w(n, 1) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out_mask[u] |= (1u << v);
        in_mask[v] |= (1u << u);
        undir_mask[u] |= (1u << v);
        undir_mask[v] |= (1u << u);
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t C = S, tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); C |= out_mask[u]; tmp &= tmp - 1; }
        return C;
    }
    uint32_t undir_nb(uint32_t A) const {
        uint32_t nb = 0, tmp = A;
        while (tmp) { int u = __builtin_ctz(tmp); nb |= undir_mask[u]; tmp &= tmp - 1; }
        return nb;
    }
    long long weight(uint32_t M) const {
        long long s = 0, tmp = M;
        while (tmp) { int u = __builtin_ctz(tmp); s += w[u]; tmp &= tmp - 1; }
        return s;
    }
    bool is_indep(uint32_t S) const {
        uint32_t tmp = S;
        while (tmp) { int u = __builtin_ctz(tmp); if (undir_mask[u] & S) return false; tmp &= tmp - 1; }
        return true;
    }
    bool is_qk(uint32_t Q) const {
        if (!is_indep(Q)) return false;
        uint32_t C = closed_out(Q);
        return closed_out(C) == ((1u << n) - 1u);
    }
    Digraph induced(uint32_t mask) const {
        vector<int> verts;
        for (int u = 0; u < n; ++u) if ((mask >> u) & 1) verts.push_back(u);
        Digraph G(verts.size());
        for (int i = 0; i < (int)verts.size(); ++i) {
            G.w[i] = w[verts[i]];
            for (int j = 0; j < (int)verts.size(); ++j) {
                if ((out_mask[verts[i]] >> verts[j]) & 1) G.add_arc(i, j);
            }
        }
        return G;
    }
};

struct HallResult {
    bool ok;
    long long deficit;
    uint32_t minA, maxA;
};

HallResult check_hall(const Digraph &H, uint32_t S) {
    uint32_t all = (1u << H.n) - 1u;
    uint32_t C = H.closed_out(S);
    uint32_t U = all & ~C;
    if (U == 0) return {true, 0, 0, 0};
    int SRC = H.n, SNK = H.n + 1;
    Dinic dinic(H.n + 2);
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; ++u) {
        if ((U >> u) & 1) {
            dinic.add_edge(SRC, u, H.w[u]);
            uint32_t nb = H.undir_mask[u] & C;
            while (nb) { int c = __builtin_ctz(nb); dinic.add_edge(u, c, INF); nb &= nb - 1; }
        } else {
            dinic.add_edge(u, SNK, H.w[u]);
        }
    }
    long long flow = dinic.max_flow(SRC, SNK);
    long long def = H.weight(U) - flow;
    if (def == 0) return {true, 0, 0, 0};
    auto reach = dinic.reachable(SRC);
    uint32_t minA = 0;
    for (int u = 0; u < H.n; ++u) if (((U >> u) & 1) && reach[u]) minA |= (1u << u);
    vector<bool> rev_vis(H.n + 2, false);
    queue<int> q; rev_vis[SNK] = true; q.push(SNK);
    while (!q.empty()) {
        int v = q.front(); q.pop();
        for (auto &e : dinic.g[v]) {
            if (dinic.g[e.to][e.rev].cap > 0 && !rev_vis[e.to]) { rev_vis[e.to] = true; q.push(e.to); }
        }
    }
    uint32_t maxA = 0;
    for (int u = 0; u < H.n; ++u) if (((U >> u) & 1) && !rev_vis[u]) maxA |= (1u << u);
    return {false, def, minA, maxA};
}

// mode: 0 = all Lemma-1 ISs; 1 = maximal Lemma-1 ISs; 2 = all WH-IS of H[A]; 3 = Lane56 peel ISs (any valid choice)
vector<uint32_t> get_IAs(const Digraph &H, uint32_t A, int mode) {
    vector<int> verts;
    for (int u = 0; u < H.n; ++u) if ((A >> u) & 1) verts.push_back(u);
    int k = verts.size();
    long long wA = H.weight(A);
    vector<uint32_t> res;
    if (mode == 3) {
        // Enumerate all Lane56 greedy peel outcomes (bounded)
        set<uint32_t> uniq;
        function<void(uint32_t, uint32_t)> peel = [&](uint32_t rem, uint32_t cur) {
            if (!rem) { uniq.insert(cur); return; }
            if (uniq.size() > 64) return;
            uint32_t tmp = rem;
            while (tmp) {
                int v = __builtin_ctz(tmp);
                uint32_t outv = (H.out_mask[v] | (1u << v)) & rem;
                uint32_t rv = (H.in_mask[v] & ~outv) & rem;
                if (H.weight(outv) > H.weight(rv)) {
                    peel(rem & ~(H.undir_mask[v] | (1u << v)), cur | (1u << v));
                }
                tmp &= tmp - 1;
            }
        };
        peel(A, 0);
        return vector<uint32_t>(uniq.begin(), uniq.end());
    }
    Digraph sub = (mode == 2) ? H.induced(A) : Digraph(0);
    function<void(int, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t cur, uint32_t forb) {
        if (idx == k) {
            if (mode == 1) {
                // check maximal in A
                if ((A & ~forb) != 0) return;
            }
            uint32_t cov = H.closed_out(cur) & A;
            if (mode == 0 || mode == 1) {
                if (2 * H.weight(cov) > wA) res.push_back(cur);
            } else if (mode == 2) {
                // map cur to sub mask
                uint32_t sm = 0;
                for (int i = 0; i < k; ++i) if ((cur >> verts[i]) & 1) sm |= (1u << i);
                if (check_hall(sub, sm).ok) res.push_back(cur);
            }
            return;
        }
        int v = verts[idx];
        dfs(idx + 1, cur, forb);
        if (!((forb >> v) & 1)) {
            dfs(idx + 1, cur | (1u << v), forb | H.undir_mask[v] | (1u << v));
        }
    };
    dfs(0, 0, 0);
    return res;
}

vector<uint32_t> find_cycle(const Digraph &H, bool use_maxA, int mode) {
    int n = H.n;
    vector<uint32_t> iss;
    for (uint32_t m = 0; m < (1u << n); ++m) if (H.is_indep(m)) iss.push_back(m);
    unordered_map<uint32_t, int> id;
    for (int i = 0; i < (int)iss.size(); ++i) id[iss[i]] = i;
    int N = iss.size();
    vector<vector<int>> adj(N);
    for (int i = 0; i < N; ++i) {
        HallResult hr = check_hall(H, iss[i]);
        if (hr.ok) continue;
        uint32_t A = use_maxA ? hr.maxA : hr.minA;
        auto IAs = get_IAs(H, A, mode);
        for (uint32_t IA : IAs) {
            uint32_t B = iss[i] & H.undir_nb(IA);
            uint32_t nxt = (iss[i] & ~B) | IA;
            adj[i].push_back(id[nxt]);
        }
    }
    vector<int> color(N, 0), parent(N, -1);
    vector<uint32_t> cyc;
    function<bool(int)> dfs = [&](int u) {
        color[u] = 1;
        for (int v : adj[u]) {
            if (color[v] == 1) {
                cyc.push_back(iss[v]);
                for (int x = u; x != v; x = parent[x]) cyc.push_back(iss[x]);
                reverse(cyc.begin(), cyc.end());
                return true;
            }
            if (color[v] == 0) {
                parent[v] = u;
                if (dfs(v)) return true;
            }
        }
        color[u] = 2;
        return false;
    };
    for (int i = 0; i < N; ++i) if (color[i] == 0 && dfs(i)) return cyc;
    return {};
}

Digraph gen_random_digraph(int n, double p_edge, double p_digon, int w_mode, mt19937_64 &rng) {
    Digraph H(n);
    uniform_real_distribution<double> uni(0.0, 1.0);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (uni(rng) < p_edge) {
                if (uni(rng) < p_digon) { H.add_arc(u, v); H.add_arc(v, u); }
                else if (uni(rng) < 0.5) H.add_arc(u, v);
                else H.add_arc(v, u);
            }
        }
    }
    for (int u = 0; u < n; ++u) {
        if (w_mode == 0) H.w[u] = 1;
        else if (w_mode == 1) H.w[u] = 1 + (rng() % 20);
        else {
            int r = rng() % 4;
            H.w[u] = (r == 0 ? 1 : (r == 1 ? 10 : (r == 2 ? 100 : 1000)));
        }
    }
    return H;
}

void print_mask(uint32_t m, int n) {
    cout << "{";
    bool first = true;
    for (int i = 0; i < n; ++i) if ((m >> i) & 1) { if (!first) cout << ","; cout << i; first = false; }
    cout << "}";
}

int main() {
    mt19937_64 rng(42);
    cout << "=== Testing Cycle Existence Across 4 Swap Modes (n=5..9, 4000 digraphs) ===\n";
    int cyc_cnt[2][4] = {};
    bool printed[4] = {};
    for (int t = 0; t < 4000; ++t) {
        int n = 5 + (t % 5);
        double p = 0.25 + 0.55 * ((rng() % 100) / 100.0);
        double pd = (t % 3 == 0) ? 0.2 : 0.0;
        int wm = t % 3;
        Digraph H = gen_random_digraph(n, p, pd, wm, rng);
        for (int ua = 0; ua < 2; ++ua) {
            for (int mode = 0; mode < 4; ++mode) {
                auto cyc = find_cycle(H, ua == 1, mode);
                if (!cyc.empty()) {
                    cyc_cnt[ua][mode]++;
                    if (!printed[mode]) {
                        printed[mode] = true;
                        cout << "  [FIRST CYCLE] mode=" << mode << " use_maxA=" << ua << " n=" << n << " len=" << cyc.size() << ": ";
                        for (auto s : cyc) { print_mask(s, n); cout << " -> "; }
                        print_mask(cyc[0], n); cout << "\n";
                        cout << "    weights: ";
                        for (int i = 0; i < n; ++i) cout << H.w[i] << (i + 1 < n ? "," : "\n");
                        cout << "    arcs: ";
                        for (int u = 0; u < n; ++u)
                            for (int v = 0; v < n; ++v)
                                if ((H.out_mask[u] >> v) & 1) cout << u << "->" << v << " ";
                        cout << "\n";
                    }
                }
            }
        }
    }
    const char* mnames[4] = {"All-Lemma1", "Maximal-Lemma1", "All-WHIS(H[A])", "All-Lane56Peel"};
    for (int mode = 0; mode < 4; ++mode) {
        cout << "  " << mnames[mode] << ": minA_cycles=" << cyc_cnt[0][mode] << " maxA_cycles=" << cyc_cnt[1][mode] << "\n";
    }

    cout << "\n=== Cograph Join Decomposition Hypothesis Tests (n=4..10, 4000 top-joins) ===\n";
    // For H = D1 bowtie D2:
    // Test H1: Does there ALWAYS exist a Q in Q(H) that is ALSO a QK of D_i (i in {1,2}) and passes WH-WLQK(H)?
    // Test H2: Does there ALWAYS exist a Q in Q(H) that is a WH-WLQK of D_i AND passes WH-WLQK(H)?
    // Test H3: Does there ALWAYS exist a Q in Q(H) that is a WH-IS of H? (i.e. WH-WLQK(H) == WH-IS(H) cap Q(H))
    // Test H4: On H = D1 bowtie D2, pick Q1 = any WH-WLQK of D1, Q2 = any WH-WLQK of D2. Does at least one of Q1, Q2 work?
    // Test H5: Let S be ANY WH-IS of H. Wait: if S subset V1 is a WH-IS of H, is S a QK of H, or can we repair S into a QK of H?
    int h1_fail = 0, h2_fail = 0, h4_fail = 0, s_not_qk = 0, all_whis_not_qk = 0;
    uniform_real_distribution<double> uni(0.0, 1.0);
    for (int t = 0; t < 4000; ++t) {
        int n = 4 + (t % 7);
        int mid = 1 + (rng() % (n - 1));
        Digraph H(n);
        double pd = (t % 3 == 0) ? 0.2 : 0.0;
        function<void(int, int, bool)> build = [&](int l, int r, bool is_join) {
            int len = r - l;
            if (len <= 1) return;
            int m = (l == 0 && r == n) ? mid : (l + 1 + (rng() % (len - 1)));
            if (is_join) {
                for (int u = l; u < m; ++u)
                    for (int v = m; v < r; ++v) {
                        if (uni(rng) < pd) { H.add_arc(u, v); H.add_arc(v, u); }
                        else if (uni(rng) < 0.5) H.add_arc(u, v);
                        else H.add_arc(v, u);
                    }
            }
            build(l, m, !is_join);
            build(m, r, !is_join);
        };
        build(0, n, true);
        int wm = t % 3;
        for (int u = 0; u < n; ++u) {
            if (wm == 0) H.w[u] = 1;
            else if (wm == 1) H.w[u] = 1 + (rng() % 50);
            else { int r = rng() % 4; H.w[u] = (r == 0 ? 1 : (r == 1 ? 10 : (r == 2 ? 100 : 1000))); }
        }
        uint32_t V1 = (1u << mid) - 1u;
        uint32_t V2 = ((1u << n) - 1u) & ~V1;
        Digraph D1 = H.induced(V1);
        Digraph D2 = H.induced(V2);

        bool ok_h1 = false, ok_h2 = false;
        vector<uint32_t> wh1, wh2;
        for (uint32_t q1 = 1; q1 < (1u << mid); ++q1) {
            if (D1.is_qk(q1) && check_hall(D1, q1).ok) wh1.push_back(q1);
        }
        for (uint32_t q2 = 1; q2 < (1u << (n - mid)); ++q2) {
            if (D2.is_qk(q2) && check_hall(D2, q2).ok) wh2.push_back(q2 << mid);
        }
        for (uint32_t Q = 1; Q < (1u << n); ++Q) {
            if (!H.is_qk(Q)) continue;
            if (!check_hall(H, Q).ok) continue;
            if ((Q & V2) == 0) {
                if (D1.is_qk(Q)) {
                    ok_h1 = true;
                    if (check_hall(D1, Q).ok) ok_h2 = true;
                }
            } else if ((Q & V1) == 0) {
                uint32_t q2 = Q >> mid;
                if (D2.is_qk(q2)) {
                    ok_h1 = true;
                    if (check_hall(D2, q2).ok) ok_h2 = true;
                }
            }
        }
        if (!ok_h1) h1_fail++;
        if (!ok_h2) h2_fail++;
        // H4: pick arbitrary WH-WLQK from D1 and D2
        bool any_pair_fails = false;
        if (!wh1.empty() && !wh2.empty()) {
            uint32_t q1 = wh1[0], q2 = wh2[0];
            bool p1 = H.is_qk(q1) && check_hall(H, q1).ok;
            bool p2 = H.is_qk(q2) && check_hall(H, q2).ok;
            if (!p1 && !p2) h4_fail++;
        }
    }
    cout << "H1 (exists WH-WLQK(H) that is a QK of D1 or D2) fails=" << h1_fail << "/4000\n";
    cout << "H2 (exists WH-WLQK(H) that is a WH-WLQK of D1 or D2) fails=" << h2_fail << "/4000\n";
    cout << "H4 (arbitrary Q1 in WH(D1) or Q2 in WH(D2) works in H) fails=" << h4_fail << "/4000\n";
    return 0;
}
