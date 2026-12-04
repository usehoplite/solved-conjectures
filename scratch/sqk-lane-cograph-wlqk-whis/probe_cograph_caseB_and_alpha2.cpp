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

mt19937_64 rng(314159);

struct CotreeNode { bool is_join; vector<int> verts; vector<CotreeNode> ch; };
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
    for (int u = 0; u < n; ++u) D.w[u] = 1 + rng() % 100;
    int idx = -1;
    for (int i = 0; i < (int)root.ch.size(); ++i) if ((int)root.ch[i].verts.size() >= 2) { idx = i; break; }
    if (idx >= 0) {
        i64 tot = weight_of(D, (1u << n) - 1u);
        for (int u : root.ch[idx].verts) D.w[u] += tot / (int)root.ch[idx].verts.size() + 1;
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
    int cb_tested = 0, cb_sf_tested = 0;
    int cb_all_S1_fail_lift = 0, cb_sf_all_S1_fail_lift = 0;
    int printed_cb = 0;
    for (int t = 0; t < 4000; ++t) {
        int n = 5 + (t % 5);
        bool dig = (t % 2 == 1);
        CotreeNode root;
        Digraph D = gen_cograph_join(n, dig, root);
        i64 totW = weight_of(D, (1u << n) - 1u);
        int hi = -1;
        for (int i = 0; i < (int)root.ch.size(); ++i) {
            if ((int)root.ch[i].verts.size() >= 2) {
                u32 pm = 0; for (int v : root.ch[i].verts) pm |= (1u << v);
                if (2 * weight_of(D, pm) > totW) { hi = i; break; }
            }
        }
        if (hi < 0) continue;
        bool sf = true;
        for (int u = 0; u < n; ++u) if (D.in[u] == 0) sf = false;
        cb_tested++;
        if (sf) cb_sf_tested++;

        u32 pm = 0; for (int v : root.ch[hi].verts) pm |= (1u << v);
        vector<int> orig;
        Digraph D1 = induced(D, pm, orig);
        vector<u32> is1;
        enum_is_rec(D1, 0, 0, (1u << D1.n) - 1u, is1);
        bool any_ok = false;
        for (u32 q1 : is1) {
            if (q1 == 0 || !is_qk(D1, q1) || !satisfies_wh(D1, q1)) continue;
            u32 q1g = 0, c1g = 0;
            u32 c1l = closed_out(D1, q1);
            for (int j = 0; j < D1.n; ++j) {
                if (q1 & (1u << j)) q1g |= (1u << orig[j]);
                if (c1l & (1u << j)) c1g |= (1u << orig[j]);
            }
            u32 z2 = (((1u << n) - 1u) ^ pm) & ~closed_out(D, c1g);
            if (z2 == 0) {
                if (2 * weight_of(D, closed_out(D, q1g)) >= totW) { any_ok = true; break; }
            } else {
                vector<int> oz;
                Digraph Hz = induced(D, z2, oz);
                vector<u32> isz;
                enum_is_rec(Hz, 0, 0, (1u << Hz.n) - 1u, isz);
                for (u32 qz : isz) {
                    if (qz == 0 || !is_qk(Hz, qz) || !satisfies_wh(Hz, qz)) continue;
                    u32 qzg = 0;
                    for (int j = 0; j < Hz.n; ++j) if (qz & (1u << j)) qzg |= (1u << oz[j]);
                    if (2 * weight_of(D, closed_out(D, qzg)) >= totW) { any_ok = true; break; }
                }
                if (any_ok) break;
            }
        }
        if (!any_ok) {
            cb_all_S1_fail_lift++;
            if (sf) {
                cb_sf_all_S1_fail_lift++;
                if (printed_cb < 2) {
                    printed_cb++;
                    cout << "[CaseB sf lift fail] n=" << n << " dig=" << dig << " heavy={";
                    for (int v : root.ch[hi].verts) cout << v << ",";
                    cout << "} w="; for (i64 x : D.w) cout << x << ",";
                    cout << "\n";
                }
            }
        }
    }
    cout << "CaseB: tested=" << cb_tested << " fail_lift=" << cb_all_S1_fail_lift
         << " | sf_tested=" << cb_sf_tested << " sf_fail_lift=" << cb_sf_all_S1_fail_lift << "\n";

    int a2_tested = 0, a2_maxcov_fail = 0, a2_whis_fail = 0;
    int printed_a2 = 0;
    for (int t = 0; t < 10000; ++t) {
        int n = 5 + (t % 7);
        bool dig = (t % 2 == 1);
        vector<u32> comp(n, 0);
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) pairs.push_back({u, v});
        shuffle(pairs.begin(), pairs.end(), rng);
        int target_ne = rng() % (pairs.size() + 1);
        int added = 0;
        for (auto [u, v] : pairs) {
            if (added >= target_ne) break;
            if ((comp[u] & comp[v]) == 0) { comp[u] |= (1u << v); comp[v] |= (1u << u); added++; }
        }
        Digraph D; D.n = n;
        D.out.assign(n, 0); D.in.assign(n, 0); D.und.assign(n, 0); D.w.assign(n, 1);
        for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) if (!(comp[u] & (1u << v))) {
            D.und[u] |= (1u << v); D.und[v] |= (1u << u);
            int r = rng() % (dig ? 5 : 2);
            if (r == 0 || r == 2) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
            else if (r == 1 || r == 3) { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
            else { D.out[u] |= (1u << v); D.in[v] |= (1u << u); D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
        }
        for (int u = 0; u < n; ++u) {
            int e = rng() % 4; i64 p = 1; while (e--) p *= 10;
            D.w[u] = (rng() % 2) ? p : (1 + rng() % 100);
        }
        a2_tested++;
        u32 best_S = 0;
        pair<i64, int> best_val = {-1, -1};
        bool any_wh = false;
        for (int u = 0; u < n; ++u) {
            u32 S = 1u << u;
            u32 C = closed_out(D, S);
            pair<i64, int> val = {weight_of(D, C), __builtin_popcount(C)};
            if (val > best_val) { best_val = val; best_S = S; }
            if (!any_wh && satisfies_wh(D, S)) any_wh = true;
        }
        for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) if (comp[u] & (1u << v)) {
            u32 S = (1u << u) | (1u << v);
            u32 C = closed_out(D, S);
            pair<i64, int> val = {weight_of(D, C), __builtin_popcount(C)};
            if (val > best_val) { best_val = val; best_S = S; }
            if (!any_wh && satisfies_wh(D, S)) any_wh = true;
        }
        if (!any_wh) a2_whis_fail++;
        if (!satisfies_wh(D, best_S)) {
            a2_maxcov_fail++;
            if (printed_a2 < 2) {
                printed_a2++;
                cout << "[alpha<=2 maxcov_IS fail] n=" << n << " dig=" << dig << " best_S=" << bitset<12>(best_S)
                     << " w="; for (i64 x : D.w) cout << x << ","; cout << "\n";
            }
        }
    }
    cout << "alpha<=2: tested=" << a2_tested << " whis_fail=" << a2_whis_fail << " maxcov_IS_fail=" << a2_maxcov_fail << "\n";

    int chi5_tested = 0, chi5_whis_fail = 0;
    for (int t = 0; t < 2000; ++t) {
        int n = 7 + (t % 5);
        bool dig = (t % 2 == 1);
        Digraph D; D.n = n;
        D.out.assign(n, 0); D.in.assign(n, 0); D.und.assign(n, 0); D.w.assign(n, 1);
        for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) {
            bool edge = (u < 5 && v < 5) || ((rng() % 100) < 60);
            if (edge) {
                D.und[u] |= (1u << v); D.und[v] |= (1u << u);
                int r = rng() % (dig ? 5 : 2);
                if (r == 0 || r == 2) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
                else if (r == 1 || r == 3) { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
                else { D.out[u] |= (1u << v); D.in[v] |= (1u << u); D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
            }
        }
        for (int u = 0; u < n; ++u) {
            int e = rng() % 4; i64 p = 1; while (e--) p *= 10;
            D.w[u] = (rng() % 2) ? p : (1 + rng() % 100);
        }
        chi5_tested++;
        vector<u32> all_is;
        enum_is_rec(D, 0, 0, (1u << n) - 1u, all_is);
        bool ok = false;
        for (u32 S : all_is) if (S && satisfies_wh(D, S)) { ok = true; break; }
        if (!ok) chi5_whis_fail++;
    }
    cout << "chi>=5: tested=" << chi5_tested << " whis_fail=" << chi5_whis_fail << "\n";
    return 0;
}
