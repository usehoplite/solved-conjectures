#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in, und;
    vector<long long> w;
    long long wV;
    void init(int N) {
        n = N;
        out.assign(n, 0); in.assign(n, 0); und.assign(n, 0);
        w.assign(n, 1); wV = n;
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v); in[v] |= (1ULL << u);
        und[u] |= (1ULL << v); und[v] |= (1ULL << u);
    }
    void recompute_wV() {
        wV = 0; for (int i = 0; i < n; i++) wV += w[i];
    }
    uint64_t cov_mask(uint64_t S) const {
        uint64_t C = S, tmp = S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C |= out[v]; }
        return C;
    }
    uint64_t dom2_mask(uint64_t S) const {
        uint64_t C = cov_mask(S), C2 = C, tmp = C & ~S;
        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; C2 |= out[v]; }
        return C2;
    }
    bool is_qk(uint64_t S) const { return dom2_mask(S) == ((1ULL << n) - 1); }
    long long weight(uint64_t mask) const {
        long long s = 0;
        while (mask) { int v = __builtin_ctzll(mask); mask &= mask - 1; s += w[v]; }
        return s;
    }
};

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> lvl, ptr;
    Dinic(int n) : N(n), g(n), lvl(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(lvl.begin(), lvl.end(), -1);
        queue<int> q; lvl[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : g[u]) if (e.cap > 0 && lvl[e.to] < 0) { lvl[e.to] = lvl[u] + 1; q.push(e.to); }
        }
        return lvl[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (!pushed || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); cid++) {
            auto &e = g[u][cid];
            if (e.cap > 0 && lvl[e.to] == lvl[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
            }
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
};

struct HallRes { long long deficit; uint64_t minA, maxA; };

HallRes check_hall(const Digraph &H, uint64_t S) {
    uint64_t all = (1ULL << H.n) - 1;
    uint64_t C = H.cov_mask(S);
    uint64_t U = all & ~C;
    int s = H.n, t = H.n + 1;
    Dinic d(H.n + 2);
    long long wU = 0;
    const long long INF = (1LL << 55);
    for (int u = 0; u < H.n; u++) {
        if (U & (1ULL << u)) {
            d.add_edge(s, u, H.w[u]);
            wU += H.w[u];
            uint64_t nb = H.und[u] & C;
            while (nb) { int c = __builtin_ctzll(nb); nb &= nb - 1; d.add_edge(u, c, INF); }
        } else {
            d.add_edge(u, t, H.w[u]);
        }
    }
    long long mf = d.max_flow(s, t);
    long long def = wU - mf;
    vector<bool> vis(H.n + 2, false);
    queue<int> q; vis[s] = true; q.push(s);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = true; q.push(e.to); }
    }
    uint64_t minA = 0;
    for (int u = 0; u < H.n; u++) if ((U & (1ULL << u)) && vis[u]) minA |= (1ULL << u);
    vector<bool> rvis(H.n + 2, false);
    rvis[t] = true; q.push(t);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (d.g[e.to][e.rev].cap > 0 && !rvis[e.to]) { rvis[e.to] = true; q.push(e.to); }
    }
    uint64_t maxA = 0;
    for (int u = 0; u < H.n; u++) if ((U & (1ULL << u)) && !rvis[u]) maxA |= (1ULL << u);
    return {def, minA, maxA};
}

// Deterministic Lane-56 peel inside H[A] (max-diff)
uint64_t det_lane56_peel(const Digraph &H, uint64_t A, bool max_diff) {
    uint64_t alive = A;
    uint64_t I = 0;
    while (alive) {
        int best_v = -1;
        long long best_diff = max_diff ? -(1LL << 60) : (1LL << 60);
        uint64_t m = alive;
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            long long wout = H.weight(H.out[v] & alive);
            long long win = H.weight(H.in[v] & alive);
            long long diff = wout - win;
            if (diff >= 0) {
                if ((max_diff && diff > best_diff) || (!max_diff && diff < best_diff)) {
                    best_diff = diff; best_v = v;
                }
            }
        }
        if (best_v == -1) { best_v = __builtin_ctzll(alive); }
        I |= (1ULL << best_v);
        alive &= ~(H.und[best_v] | (1ULL << best_v));
    }
    return I;
}

struct CotreeNode {
    bool is_leaf, is_join;
    int v;
    vector<CotreeNode> ch;
    uint64_t mask;
};

CotreeNode build_cotree(vector<int> verts, bool must_join, mt19937_64 &rng) {
    CotreeNode node;
    node.mask = 0; for (int x : verts) node.mask |= (1ULL << x);
    if (verts.size() == 1) { node.is_leaf = true; node.is_join = false; node.v = verts[0]; return node; }
    node.is_leaf = false; node.is_join = must_join;
    int k = uniform_int_distribution<int>(2, min((int)verts.size(), 5))(rng);
    vector<vector<int>> parts(k);
    for (int i = 0; i < k; i++) parts[i].push_back(verts[i]);
    for (int i = k; i < (int)verts.size(); i++) parts[rng() % k].push_back(verts[i]);
    for (int i = 0; i < k; i++) node.ch.push_back(build_cotree(parts[i], !must_join, rng));
    return node;
}

void add_cotree_edges(const CotreeNode &node, Digraph &H, mt19937_64 &rng, double digon_p) {
    if (node.is_leaf) return;
    for (auto &c : node.ch) add_cotree_edges(c, H, rng, digon_p);
    if (node.is_join) {
        for (size_t i = 0; i < node.ch.size(); i++) {
            for (size_t j = i + 1; j < node.ch.size(); j++) {
                uint64_t m1 = node.ch[i].mask;
                while (m1) {
                    int u = __builtin_ctzll(m1); m1 &= m1 - 1;
                    uint64_t m2 = node.ch[j].mask;
                    while (m2) {
                        int v = __builtin_ctzll(m2); m2 &= m2 - 1;
                        double r = uniform_real_distribution<double>(0, 1)(rng);
                        if (r < digon_p) { H.add_arc(u, v); H.add_arc(v, u); }
                        else if (rng() & 1) H.add_arc(u, v);
                        else H.add_arc(v, u);
                    }
                }
            }
        }
    }
}

void enum_is_sub(const Digraph &H, uint64_t cur, uint64_t avail, vector<uint64_t> &res) {
    if (cur) res.push_back(cur);
    uint64_t m = avail;
    while (m) {
        int v = __builtin_ctzll(m); m &= m - 1;
        enum_is_sub(H, cur | (1ULL << v), m & ~H.und[v], res);
    }
}

int main() {
    mt19937_64 rng(2026120499ULL);

    // =========================================================================
    // PART 1: Aggressive SA hunting ANY Hall-Violator Swap cycle on alpha<=2
    // Testing: (minA, max_diff), (minA, min_diff), (maxA, max_diff), (maxA, min_diff)
    // =========================================================================
    int cycles_found[4] = {0, 0, 0, 0};
    int max_chain[4] = {0, 0, 0, 0};
    bool printed_cyc = false;
    for (int restart = 0; restart < 250; restart++) {
        int n = 6 + (restart % 9); // 6..14
        Digraph H; H.init(n);
        vector<uint64_t> comp(n, 0);
        if (restart % 3 == 0) {
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                int d = ((i % 5) - (j % 5) + 5) % 5;
                if (d == 1 || d == 4) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
            }
        } else if (restart % 3 == 1) {
            int a = n / 2;
            for (int i = 0; i < a; i++) for (int j = a; j < n; j++)
                if (rng() % 3 != 0) { comp[i] |= (1ULL << j); comp[j] |= (1ULL << i); }
        } else {
            // Petersen-like or random maximal triangle-free
            vector<pair<int,int>> pairs;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pairs.push_back({i, j});
            shuffle(pairs.begin(), pairs.end(), rng);
            for (auto [u, v] : pairs)
                if ((comp[u] & comp[v]) == 0 && (rng() % 2 == 0)) { comp[u] |= (1ULL << v); comp[v] |= (1ULL << u); }
        }
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            if (comp[i] & (1ULL << j)) continue;
            if (rng() & 1) H.add_arc(i, j); else H.add_arc(j, i);
        }
        for (int i = 0; i < n; i++) H.w[i] = uniform_int_distribution<long long>(1, 30)(rng);
        H.recompute_wV();

        auto test_graph = [&](const Digraph &D) -> pair<int, int> {
            int best_l = 0, any_c = 0;
            for (int mode = 0; mode < 4; mode++) {
                bool use_minA = (mode < 2);
                bool max_diff = (mode % 2 == 0);
                // Test all singletons as starts
                for (int s = 0; s < D.n; s++) {
                    uint64_t S = 1ULL << s;
                    uint64_t seen[25];
                    int st = 0;
                    while (st < 20) {
                        bool cyc = false;
                        for (int k = 0; k < st; k++) if (seen[k] == S) { cyc = true; break; }
                        if (cyc) {
                            cycles_found[mode]++;
                            any_c = 1;
                            if (!printed_cyc) {
                                printed_cyc = true;
                                cout << "FOUND ALPHA<=2 SWAP CYCLE! mode=" << mode << " n=" << D.n << " st=" << st << "\n";
                                cout << "  w:"; for (int i = 0; i < D.n; i++) cout << " " << D.w[i]; cout << "\n";
                                cout << "  cycle:"; for (int k = 0; k < st; k++) cout << " " << seen[k]; cout << " -> " << S << "\n";
                                cout << "  arcs:";
                                for (int i = 0; i < D.n; i++) for (int j = 0; j < D.n; j++) if (D.out[i] & (1ULL << j)) cout << " (" << i << "," << j << ")";
                                cout << "\n";
                            }
                            return {100, 1};
                        }
                        seen[st++] = S;
                        auto hr = check_hall(D, S);
                        if (hr.deficit == 0) break;
                        uint64_t A = use_minA ? hr.minA : hr.maxA;
                        uint64_t IA = det_lane56_peel(D, A, max_diff);
                        uint64_t nu = IA, tmp = IA;
                        while (tmp) { int v = __builtin_ctzll(tmp); tmp &= tmp - 1; nu |= D.und[v]; }
                        S = IA | (S & ~nu);
                    }
                    max_chain[mode] = max(max_chain[mode], st);
                    best_l = max(best_l, st);
                }
            }
            return {best_l, any_c};
        };

        auto [cur_l, cur_c] = test_graph(H);
        for (int step = 0; step < 80 && !printed_cyc; step++) {
            Digraph cand = H;
            int op = rng() % 2;
            if (op == 0) {
                int u = rng() % n, v = rng() % n;
                if (u != v && (cand.und[u] & (1ULL << v))) {
                    bool uv = cand.out[u] & (1ULL << v);
                    cand.out[u] &= ~(1ULL << v); cand.in[v] &= ~(1ULL << u);
                    cand.out[v] &= ~(1ULL << u); cand.in[u] &= ~(1ULL << v);
                    if (uv) cand.add_arc(v, u); else cand.add_arc(u, v);
                }
            } else {
                int u = rng() % n;
                cand.w[u] = max(1LL, min(200LL, cand.w[u] + uniform_int_distribution<long long>(-10, 15)(rng)));
                cand.recompute_wV();
            }
            auto [l, c] = test_graph(cand);
            if (l >= cur_l || uniform_real_distribution<double>(0, 1)(rng) < 0.08) { H = cand; cur_l = l; }
        }
    }
    cout << "[PART 1 Alpha<=2 Swap SA] cycles=(" << cycles_found[0] << "," << cycles_found[1] << "," << cycles_found[2] << "," << cycles_found[3] << ")"
         << " max_chain=(" << max_chain[0] << "," << max_chain[1] << "," << max_chain[2] << "," << max_chain[3] << ")\n";

    // =========================================================================
    // PART 2: Cograph Join: Test Universal Join Twin-Class QK family vs ALL QKs!
    // For each part D_i, look at inclusion-maximal O(u) = N^+(u) cap (V \ D_i) classes B <= D_i.
    // Check if U_i U_{maximal B <= D_i} Q(H[B]) ALWAYS contains a Plain-WLQK>=1/2 and WH-WLQK!
    // =========================================================================
    int cg_trials = 15000, twin_plain_fail = 0, twin_wh_fail = 0;
    for (int t = 0; t < cg_trials; t++) {
        int n = 7 + (t % 7); // 7..13
        vector<int> verts(n); iota(verts.begin(), verts.end(), 0);
        CotreeNode root = build_cotree(verts, true, rng);
        Digraph H; H.init(n);
        add_cotree_edges(root, H, rng, (t % 3 == 0) ? 0.15 : 0.0);
        for (int i = 0; i < n; i++) {
            int r = t % 3;
            if (r == 0) H.w[i] = uniform_int_distribution<long long>(1, 100)(rng);
            else if (r == 1) H.w[i] = 1LL << uniform_int_distribution<int>(0, 10)(rng);
            else H.w[i] = uniform_int_distribution<long long>(1, 5)(rng);
        }
        if (t % 2 == 0 && !root.ch[0].is_leaf) {
            uint64_t m0 = root.ch[0].mask;
            while (m0) { int v = __builtin_ctzll(m0); m0 &= m0 - 1; H.w[v] *= 10; }
        }
        H.recompute_wV();
        uint64_t all = (1ULL << n) - 1;

        bool ok_plain = false, ok_wh = false;
        for (auto &ch : root.ch) {
            uint64_t Di = ch.mask;
            uint64_t ext = all & ~Di;
            // Group vertices of Di by O(u) = out[u] & ext
            map<uint64_t, uint64_t> classes;
            uint64_t m = Di;
            while (m) {
                int u = __builtin_ctzll(m); m &= m - 1;
                classes[H.out[u] & ext] |= (1ULL << u);
            }
            // Keep only inclusion-maximal keys
            for (auto &[O1, B1] : classes) {
                bool maximal = true;
                for (auto &[O2, B2] : classes) {
                    if (O1 != O2 && ((O1 & O2) == O1)) { maximal = false; break; }
                }
                if (!maximal) continue;
                // Enumerate IS inside B1 that are QKs of H!
                vector<uint64_t> ISs;
                enum_is_sub(H, 0, B1, ISs);
                for (uint64_t Q : ISs) {
                    if (H.is_qk(Q)) {
                        if (H.weight(H.cov_mask(Q)) * 2 >= H.wV) ok_plain = true;
                        if (check_hall(H, Q).deficit == 0) ok_wh = true;
                    }
                }
            }
        }
        if (!ok_plain) twin_plain_fail++;
        if (!ok_wh) twin_wh_fail++;
    }
    cout << "[PART 2 Cograph Twin-Class QKs] trials=" << cg_trials
         << " twin_plain_fail=" << twin_plain_fail
         << " twin_wh_fail=" << twin_wh_fail << "\n";
    return 0;
}
