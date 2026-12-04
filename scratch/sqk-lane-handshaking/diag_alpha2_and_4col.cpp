#include <bits/stdc++.h>
using namespace std;
using u32 = uint32_t;

struct Digraph {
    int n;
    vector<u32> out, in;
    Digraph(int n_ = 0) : n(n_), out(n_, 0), in(n_, 0) {}
    void add_edge(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    void rem_edge(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    bool has_edge(int u, int v) const { return (out[u] >> v) & 1u; }
    u32 closed_out(u32 mask) const {
        u32 res = mask, m = mask;
        while (m) { int u = __builtin_ctz(m); res |= out[u]; m &= m - 1; }
        return res;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    bool is_indom_free() const {
        for (int w = 0; w < n; ++w) {
            u32 m = out[w];
            while (m) {
                int v = __builtin_ctz(m);
                if ((in[w] & ~in[v]) == 0) return false;
                m &= m - 1;
            }
        }
        return true;
    }
    vector<pair<u32, u32>> all_qks() const {
        u32 all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
        vector<u32> adj(n);
        for (int i = 0; i < n; ++i) adj[i] = out[i] | in[i];
        vector<pair<u32, u32>> raw;
        function<void(int, u32, u32, u32)> dfs = [&](int start, u32 Q, u32 forbid, u32 N1) {
            if (Q != 0 && closed_out(N1) == all_mask) raw.push_back({N1, Q});
            for (int v = start; v < n; ++v) {
                if ((forbid >> v) & 1u) continue;
                dfs(v + 1, Q | (1u << v), forbid | adj[v] | (1u << v), N1 | (1u << v) | out[v]);
            }
        };
        dfs(0, 0, 0, 0);
        return raw;
    }
    // Check if D[M(x)] kings all lift to Q(D)
    int count_blocked_verts(const vector<pair<u32, u32>>& qks) const {
        u32 un = 0;
        for (auto& p : qks) un |= p.second;
        return n - __builtin_popcount(un);
    }
};

bool solve_dh(int n, const vector<pair<u32, u32>>& qks, vector<int>& assign) {
    int m = (int)qks.size();
    vector<vector<int>> dom(n);
    for (int x = 0; x < n; ++x) {
        for (int i = 0; i < m; ++i) if ((qks[i].first >> x) & 1u) dom[x].push_back(i);
        if (dom[x].empty()) return false;
    }
    assign.assign(n, -1);
    vector<int> assigned(n, 0);
    function<bool(int, vector<vector<int>>&)> bt = [&](int depth, vector<vector<int>>& cur) -> bool {
        if (depth == n) return true;
        int bx = -1; size_t bsz = 1e9;
        for (int x = 0; x < n; ++x) if (!assigned[x]) {
            if (cur[x].empty()) return false;
            if (cur[x].size() < bsz) { bsz = cur[x].size(); bx = x; }
        }
        assigned[bx] = 1;
        for (int qi : cur[bx]) {
            assign[bx] = qi;
            u32 cov = qks[qi].first;
            vector<vector<int>> nxt = cur;
            bool ok = true;
            for (int y = 0; y < n; ++y) {
                if (assigned[y] || ((cov >> y) & 1u)) continue;
                vector<int> f;
                for (int qj : nxt[y]) if ((qks[qj].first >> bx) & 1u) f.push_back(qj);
                if (f.empty()) { ok = false; break; }
                nxt[y] = move(f);
            }
            if (ok && bt(depth + 1, nxt)) return true;
        }
        assigned[bx] = 0; assign[bx] = -1;
        return false;
    };
    return bt(0, dom);
}

// For a 4-colorable digraph with coloring col[v] in {0,1,2,3}:
// Construct the "bipartite-kernel lift" family Q_bip(D):
// For every partition of {0,1,2,3} into S = {a,b} and T = {c,d},
// for every 1-kernel K of D[S] and every 1-kernel L of D[V \ N^+[K]],
// Q = L U (K \ N^+(L)) is ALWAYS in Q(D)!
// Check if THIS tiny family Q_bip(D) ALREADY admits DH or FH!
vector<pair<u32, u32>> bipartite_kernels_of_subset(const Digraph& D, u32 sub) {
    vector<int> verts;
    for (int i = 0; i < D.n; ++i) if ((sub >> i) & 1u) verts.push_back(i);
    int k = (int)verts.size();
    vector<u32> adj(D.n);
    for (int i = 0; i < D.n; ++i) adj[i] = D.out[i] | D.in[i];
    vector<pair<u32, u32>> res;
    function<void(int, u32, u32, u32)> dfs = [&](int idx, u32 K, u32 forbid, u32 N1) {
        if ((N1 & sub) == sub) {
            res.push_back({N1, K});
            return;
        }
        if (idx == k) return;
        int v = verts[idx];
        if (!((forbid >> v) & 1u)) {
            dfs(idx + 1, K | (1u << v), forbid | adj[v] | (1u << v), N1 | (1u << v) | D.out[v]);
        }
        dfs(idx + 1, K, forbid, N1);
    };
    dfs(0, 0, 0, 0);
    return res;
}

int main() {
    mt19937 rng(777888999);

    // 1. Find blocked in-domination-free alpha(D)<=2 digraphs on n=7,8,9
    cout << "=== 1. Blocked in-domination-free alpha(D)<=2 digraphs ===\n";
    for (int n : {7, 8, 9}) {
        int found_indom_free = 0, found_blocked = 0, found_not_1out = 0;
        int max_blocked = 0;
        Digraph sample_blocked(n);
        for (int t = 0; t < 30000; ++t) {
            Digraph D(n);
            vector<u32> nonadj(n, 0);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if ((rng() % 100 < 35) && ((nonadj[u] & nonadj[v]) == 0)) {
                        nonadj[u] |= (1u << v); nonadj[v] |= (1u << u);
                    } else {
                        if (rng() & 1) D.add_edge(u, v); else D.add_edge(v, u);
                    }
                }
            if (!D.is_source_free() || !D.is_indom_free()) continue;
            found_indom_free++;
            auto qks = D.all_qks();
            int b = D.count_blocked_verts(qks);
            if (b > 0) {
                found_blocked++;
                if (b > max_blocked) { max_blocked = b; sample_blocked = D; }
                // Check 1-out-covered on blocked vertices
                for (int x = 0; x < n; ++x) {
                    u32 req = (1u << x) | D.out[x];
                    bool ok = false;
                    for (auto& q : qks) if ((q.first & req) == req) { ok = true; break; }
                    if (!ok) { found_not_1out++; break; }
                }
            }
        }
        cout << "n=" << n << ": indom_free=" << found_indom_free
             << ", with_blocked=" << found_blocked
             << ", max_blocked=" << max_blocked
             << ", not_1_out_covered=" << found_not_1out << "\n";
        if (max_blocked > 0 && n == 7) {
            auto qks = sample_blocked.all_qks();
            cout << "  Sample n=7 blocked alpha<=2: |Q|=" << qks.size() << ", edges=[";
            bool first = true;
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v)
                if (sample_blocked.has_edge(u, v)) { if (!first) cout << ","; cout << "(" << u << "," << v << ")"; first = false; }
            cout << "]\n";
            u32 un = 0; for (auto& q : qks) un |= q.second;
            cout << "  Blocked verts:";
            for (int x = 0; x < n; ++x) if (!((un >> x) & 1u)) cout << " " << x;
            cout << "\n";
            cout << "  QKs (Q -> N^+[Q]):\n";
            for (auto& q : qks) {
                cout << "    {";
                for (int i = 0; i < n; ++i) if ((q.second >> i) & 1u) cout << i << ",";
                cout << "} -> {";
                for (int i = 0; i < n; ++i) if ((q.first >> i) & 1u) cout << i << ",";
                cout << "}\n";
            }
        }
    }

    // 2. Test 4-colorable Q_bip(D) family for DH!
    cout << "\n=== 2. Testing 4-colorable Q_bip(D) (bipartite-kernel lifts) for DH ===\n";
    int splits[6][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}, {2,3,0,1}, {1,3,0,2}, {1,2,0,3}};
    for (int n : {8, 9, 10}) {
        int trials = 1000, qbip_dh_fail = 0, full_dh_fail = 0;
        for (int t = 0; t < trials; ++t) {
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < n; ++i) col[i] = i % 4;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (col[u] == col[v]) continue;
                    int k = rng() % 3;
                    if (k == 1) D.add_edge(u, v); else if (k == 2) D.add_edge(v, u);
                }
            if (!D.is_source_free()) continue;
            // Build Q_bip(D): for each ordered split (S, T) of the 4 colors,
            // take 1-kernels K of D[S] and 1-kernels L of D[V \ N^+[K]], form Q = L U (K \ N^+(L))
            vector<pair<u32, u32>> qbip;
            u32 all_mask = (1u << n) - 1u;
            for (int sp = 0; sp < 6; ++sp) {
                u32 S = 0;
                for (int i = 0; i < n; ++i) if (col[i] == splits[sp][0] || col[i] == splits[sp][1]) S |= (1u << i);
                auto Ks = bipartite_kernels_of_subset(D, S);
                for (auto& [NK, K] : Ks) {
                    u32 rem = all_mask & ~NK;
                    if (rem == 0) {
                        qbip.push_back({NK, K});
                        continue;
                    }
                    auto Ls = bipartite_kernels_of_subset(D, rem);
                    for (auto& [NL, L] : Ls) {
                        u32 Q = L | (K & ~NL);
                        u32 NQ = D.closed_out(Q);
                        qbip.push_back({NQ, Q});
                    }
                }
            }
            vector<int> assign;
            if (!solve_dh(n, qbip, assign)) {
                qbip_dh_fail++;
            }
        }
        cout << "4-colorable n=" << n << " (source-free subset of " << trials << "): Q_bip DH_fail=" << qbip_dh_fail << "\n";
    }
    return 0;
}
