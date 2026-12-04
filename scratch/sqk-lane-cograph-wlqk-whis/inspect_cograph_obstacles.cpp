#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;
using i64 = long long;

struct Digraph {
    int n;
    vector<u32> out, in, und;
    vector<i64> w;
};

struct Dinic {
    struct Edge { int to, rev; i64 cap; };
    int N; vector<vector<Edge>> G; vector<int> level, it;
    Dinic(int n) : N(n), G(n), level(n), it(n) {}
    void add_edge(int u, int v, i64 c) {
        G[u].push_back({v, (int)G[v].size(), c});
        G[v].push_back({u, (int)G[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q; level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : G[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
        }
        return level[t] >= 0;
    }
    i64 dfs(int u, int t, i64 f) {
        if (u == t) return f;
        for (int &i = it[u]; i < (int)G[u].size(); ++i) {
            auto &e = G[u][i];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                i64 pushed = dfs(e.to, t, min(f, e.cap));
                if (pushed > 0) { e.cap -= pushed; G[e.to][e.rev].cap += pushed; return pushed; }
            }
        }
        return 0;
    }
    i64 max_flow(int s, int t) {
        i64 flow = 0;
        while (bfs(s, t)) { fill(it.begin(), it.end(), 0); while (i64 p = dfs(s, t, (i64)4e18)) flow += p; }
        return flow;
    }
};

u32 closed_out(const Digraph &D, u32 S) {
    u32 C = S, x = S;
    while (x) { int u = __builtin_ctz(x); x &= x - 1; C |= D.out[u]; }
    return C;
}
bool is_is(const Digraph &D, u32 S) {
    u32 x = S;
    while (x) { int u = __builtin_ctz(x); x &= x - 1; if (D.und[u] & S) return false; }
    return true;
}
bool is_qk(const Digraph &D, u32 S) {
    if (!is_is(D, S)) return false;
    return closed_out(D, closed_out(D, S)) == ((1u << D.n) - 1u);
}
i64 weight_of(const Digraph &D, u32 mask) {
    i64 s = 0;
    while (mask) { int u = __builtin_ctz(mask); mask &= mask - 1; s += D.w[u]; }
    return s;
}
bool satisfies_wh(const Digraph &D, u32 S) {
    u32 all = (1u << D.n) - 1u, C = closed_out(D, S), U = all ^ C;
    i64 wU = weight_of(D, U);
    if (wU == 0) return true;
    if (weight_of(D, C) < wU) return false;
    Dinic din(D.n + 2);
    int s = D.n, t = D.n + 1;
    for (int u = 0; u < D.n; ++u) {
        if (U & (1u << u)) {
            if (D.w[u] > 0) din.add_edge(s, u, D.w[u]);
            u32 nb = D.und[u] & C;
            while (nb) { int v = __builtin_ctz(nb); nb &= nb - 1; din.add_edge(u, v, (i64)1e15); }
        } else if (D.w[u] > 0) din.add_edge(u, t, D.w[u]);
    }
    return din.max_flow(s, t) == wU;
}

struct CotreeNode { bool is_join; vector<int> verts; vector<CotreeNode> ch; };
mt19937_64 rng(999);

void build_cograph_rec(int l, int r, bool want_join, vector<u32> &und, CotreeNode &node) {
    node.is_join = want_join;
    for (int i = l; i < r; ++i) node.verts.push_back(i);
    int len = r - l;
    if (len == 1) return;
    int k = 2;
    if (len >= 3 && (rng() % 3 == 0)) k = 2 + (rng() % min(4, len - 1));
    vector<int> cuts{l}, pts(len - 1);
    iota(pts.begin(), pts.end(), l + 1);
    shuffle(pts.begin(), pts.end(), rng);
    pts.resize(k - 1); sort(pts.begin(), pts.end());
    for (int p : pts) cuts.push_back(p); cuts.push_back(r);
    node.ch.resize(k);
    for (int i = 0; i < k; ++i) build_cograph_rec(cuts[i], cuts[i + 1], !want_join, und, node.ch[i]);
    if (want_join)
        for (int i = 0; i < k; ++i) for (int j = i + 1; j < k; ++j)
            for (int u : node.ch[i].verts) for (int v : node.ch[j].verts) {
                und[u] |= (1u << v); und[v] |= (1u << u);
            }
}

Digraph gen_cograph_join(int n, bool dig, CotreeNode &root) {
    Digraph D; D.n = n;
    D.out.assign(n, 0); D.in.assign(n, 0); D.und.assign(n, 0); D.w.assign(n, 1);
    root = CotreeNode{};
    build_cograph_rec(0, n, true, D.und, root);
    for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) if (D.und[u] & (1u << v)) {
        int r = rng() % (dig ? 5 : 2);
        if (r == 0 || r == 2) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
        else if (r == 1 || r == 3) { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
        else { D.out[u] |= (1u << v); D.in[v] |= (1u << u); D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
    }
    for (int u = 0; u < n; ++u) {
        int e = rng() % 4; i64 p = 1; while (e--) p *= 10;
        D.w[u] = (rng() % 2) ? p : (1 + rng() % 50);
    }
    return D;
}

void enum_is_rec(const Digraph &D, int idx, u32 cur, u32 avail, vector<u32> &res) {
    res.push_back(cur);
    for (int v = idx; v < D.n; ++v)
        if (avail & (1u << v)) enum_is_rec(D, v + 1, cur | (1u << v), avail & ~D.und[v] & ~((1u << (v + 1)) - 1u), res);
}

Digraph induced(const Digraph &D, u32 mask, vector<int> &orig) {
    orig.clear();
    for (int u = 0; u < D.n; ++u) if (mask & (1u << u)) orig.push_back(u);
    int m = orig.size();
    Digraph H; H.n = m;
    H.out.assign(m, 0); H.in.assign(m, 0); H.und.assign(m, 0); H.w.assign(m, 0);
    for (int i = 0; i < m; ++i) {
        int u = orig[i]; H.w[i] = D.w[u];
        for (int j = 0; j < m; ++j) {
            int v = orig[j];
            if (D.out[u] & (1u << v)) { H.out[i] |= (1u << j); H.in[j] |= (1u << i); }
            if (D.und[u] & (1u << v)) H.und[i] |= (1u << j);
        }
    }
    return H;
}

int main() {
    int thm22_actual_fail = 0;
    int thm22_wh_actual_fail = 0;
    int printed_plain = 0, printed_caseB = 0;

    for (int trial = 0; trial < 5000; ++trial) {
        int n = 4 + (trial % 6); // 4..9
        bool dig = (trial % 2 == 1);
        CotreeNode root;
        Digraph D = gen_cograph_join(n, dig, root);
        i64 totW = weight_of(D, (1u << n) - 1u);

        // Check if ANY Q_i in Q(D_i) (for any part D_i) lifts via Thm 2.2 to an ACTUAL Plain-WLQK / WH-WLQK of H
        bool any_plain_lift = false;
        bool any_wh_lift = false;
        for (auto &ch : root.ch) {
            u32 pm = 0; for (int v : ch.verts) pm |= (1u << v);
            vector<int> orig;
            Digraph Di = induced(D, pm, orig);
            vector<u32> is_di;
            enum_is_rec(Di, 0, 0, (1u << Di.n) - 1u, is_di);
            for (u32 q : is_di) {
                if (q == 0 || !is_qk(Di, q)) continue;
                u32 q_glob = 0, ci_glob = 0;
                u32 ci_loc = closed_out(Di, q);
                for (int j = 0; j < Di.n; ++j) {
                    if (q & (1u << j)) q_glob |= (1u << orig[j]);
                    if (ci_loc & (1u << j)) ci_glob |= (1u << orig[j]);
                }
                u32 zi = (((1u << n) - 1u) ^ pm) & ~closed_out(D, ci_glob);
                if (zi == 0) {
                    if (2 * weight_of(D, closed_out(D, q_glob)) >= totW) {
                        any_plain_lift = true;
                        if (satisfies_wh(D, q_glob)) any_wh_lift = true;
                    }
                } else {
                    vector<int> oz;
                    Digraph Hz = induced(D, zi, oz);
                    vector<u32> is_z;
                    enum_is_rec(Hz, 0, 0, (1u << Hz.n) - 1u, is_z);
                    for (u32 qz : is_z) {
                        if (qz == 0 || !is_qk(Hz, qz)) continue;
                        u32 qz_glob = 0;
                        for (int j = 0; j < Hz.n; ++j) if (qz & (1u << j)) qz_glob |= (1u << oz[j]);
                        if (2 * weight_of(D, closed_out(D, qz_glob)) >= totW) {
                            any_plain_lift = true;
                            if (satisfies_wh(D, qz_glob)) any_wh_lift = true;
                        }
                    }
                }
            }
        }
        if (!any_plain_lift) {
            thm22_actual_fail++;
            if (printed_plain < 2) {
                printed_plain++;
                cout << "[thm22_plain_actual_fail] n=" << n << " dig=" << dig << " w=";
                for (i64 x : D.w) cout << x << ",";
                cout << " parts=";
                for (auto &ch : root.ch) { cout << "{"; for (int v : ch.verts) cout << v << ","; cout << "}"; }
                cout << "\n";
            }
        }
        if (!any_wh_lift) thm22_wh_actual_fail++;

        // Print smallest Case B (n <= 6) where NO WH-WLQK lies in heavy D1
        int heavy_idx = -1;
        for (int i = 0; i < (int)root.ch.size(); ++i) {
            if ((int)root.ch[i].verts.size() >= 2) {
                u32 pm = 0; for (int v : root.ch[i].verts) pm |= (1u << v);
                if (2 * weight_of(D, pm) > totW) { heavy_idx = i; break; }
            }
        }
        if (heavy_idx >= 0 && n <= 6 && printed_caseB < 2) {
            u32 hm = 0; for (int v : root.ch[heavy_idx].verts) hm |= (1u << v);
            vector<u32> all_is;
            enum_is_rec(D, 0, 0, (1u << n) - 1u, all_is);
            bool in_d1 = false;
            vector<u32> in_v2;
            for (u32 S : all_is) {
                if (S == 0 || !is_qk(D, S)) continue;
                if (satisfies_wh(D, S)) {
                    if ((S & hm) == S) in_d1 = true;
                    else in_v2.push_back(S);
                }
            }
            if (!in_d1 && !in_v2.empty()) {
                printed_caseB++;
                cout << "\n[CaseB only_V2] n=" << n << " dig=" << dig << " heavy_part={";
                for (int v : root.ch[heavy_idx].verts) cout << v << ",";
                cout << "} w="; for (i64 x : D.w) cout << x << ",";
                cout << "\n  arcs:";
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (D.out[u] & (1u << v)) cout << " " << u << "->" << v;
                cout << "\n  WH-WLQKs in V2:";
                for (u32 q : in_v2) {
                    cout << " {";
                    for (int u = 0; u < n; ++u) if (q & (1u << u)) cout << u << ",";
                    cout << "}(cov=" << weight_of(D, closed_out(D, q)) << "/" << totW << ")";
                }
                cout << "\n";
            }
        }
    }
    cout << "\nthm22_plain_actual_fail=" << thm22_actual_fail << " / 5000\n";
    cout << "thm22_wh_actual_fail=" << thm22_wh_actual_fail << " / 5000\n";
    return 0;
}
