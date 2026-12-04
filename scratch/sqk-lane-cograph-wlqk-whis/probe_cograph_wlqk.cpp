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
    int N;
    vector<vector<Edge>> G;
    vector<int> level, it;
    Dinic(int n) : N(n), G(n), level(n), it(n) {}
    void add_edge(int u, int v, i64 c) {
        G[u].push_back({v, (int)G[v].size(), c});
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
    i64 dfs(int u, int t, i64 f) {
        if (u == t) return f;
        for (int &i = it[u]; i < (int)G[u].size(); ++i) {
            auto &e = G[u][i];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                i64 pushed = dfs(e.to, t, min(f, e.cap));
                if (pushed > 0) {
                    e.cap -= pushed;
                    G[e.to][e.rev].cap += pushed;
                    return pushed;
                }
            }
        }
        return 0;
    }
    i64 max_flow(int s, int t) {
        i64 flow = 0;
        while (bfs(s, t)) {
            fill(it.begin(), it.end(), 0);
            while (i64 pushed = dfs(s, t, (i64)4e18)) flow += pushed;
        }
        return flow;
    }
};

u32 closed_out(const Digraph &D, u32 S) {
    u32 C = S;
    u32 x = S;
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
    u32 C = closed_out(D, S);
    u32 C2 = closed_out(D, C);
    return C2 == ((1u << D.n) - 1u);
}

i64 weight_of(const Digraph &D, u32 mask) {
    i64 s = 0;
    while (mask) { int u = __builtin_ctz(mask); mask &= mask - 1; s += D.w[u]; }
    return s;
}

bool satisfies_wh(const Digraph &D, u32 S) {
    u32 all = (1u << D.n) - 1u;
    u32 C = closed_out(D, S);
    u32 U = all ^ C;
    i64 wU = weight_of(D, U);
    if (wU == 0) return true;
    int s = D.n, t = D.n + 1;
    Dinic din(D.n + 2);
    for (int u = 0; u < D.n; ++u) {
        if (U & (1u << u)) {
            if (D.w[u] > 0) din.add_edge(s, u, D.w[u]);
            u32 nbrs = D.und[u] & C;
            while (nbrs) {
                int v = __builtin_ctz(nbrs); nbrs &= nbrs - 1;
                din.add_edge(u, v, (i64)1e15);
            }
        } else {
            if (D.w[u] > 0) din.add_edge(u, t, D.w[u]);
        }
    }
    return din.max_flow(s, t) == wU;
}

struct CotreeNode {
    bool is_join;
    vector<int> verts;
    vector<CotreeNode> ch;
};

mt19937_64 rng(42);

void build_cograph_rec(int l, int r, bool want_join, vector<u32> &und, CotreeNode &node) {
    node.is_join = want_join;
    for (int i = l; i < r; ++i) node.verts.push_back(i);
    int len = r - l;
    if (len == 1) return;
    int k = 2;
    if (len >= 3 && (rng() % 3 == 0)) k = 2 + (rng() % min(4, len - 1));
    vector<int> cuts;
    cuts.push_back(l);
    vector<int> pts(len - 1);
    iota(pts.begin(), pts.end(), l + 1);
    shuffle(pts.begin(), pts.end(), rng);
    pts.resize(k - 1);
    sort(pts.begin(), pts.end());
    for (int p : pts) cuts.push_back(p);
    cuts.push_back(r);

    node.ch.resize(k);
    for (int i = 0; i < k; ++i) {
        build_cograph_rec(cuts[i], cuts[i + 1], !want_join, und, node.ch[i]);
    }
    if (want_join) {
        for (int i = 0; i < k; ++i)
            for (int j = i + 1; j < k; ++j)
                for (int u : node.ch[i].verts)
                    for (int v : node.ch[j].verts) {
                        und[u] |= (1u << v);
                        und[v] |= (1u << u);
                    }
    }
}

Digraph gen_cograph_join(int n, bool allow_digons, bool heavy_part1, CotreeNode &root) {
    Digraph D;
    D.n = n;
    D.out.assign(n, 0); D.in.assign(n, 0); D.und.assign(n, 0); D.w.assign(n, 1);
    root = CotreeNode{};
    build_cograph_rec(0, n, true, D.und, root);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (D.und[u] & (1u << v)) {
                int r = rng() % (allow_digons ? 5 : 2);
                if (r == 0 || r == 2) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
                else if (r == 1 || r == 3) { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
                else {
                    D.out[u] |= (1u << v); D.in[v] |= (1u << u);
                    D.out[v] |= (1u << u); D.in[u] |= (1u << v);
                }
            }
        }
    }
    int mode = rng() % 4;
    for (int u = 0; u < n; ++u) {
        if (mode == 0) D.w[u] = 1 + rng() % 100;
        else if (mode == 1) { int e = rng() % 4; D.w[u] = (e==0?1:(e==1?10:(e==2?100:1000))); }
        else if (mode == 2) D.w[u] = (rng() % 5 == 0 ? 0 : 1 + rng() % 50);
        else D.w[u] = 1 + rng() % 10;
    }
    if (heavy_part1 && !root.ch.empty()) {
        int idx = -1;
        for (int i = 0; i < (int)root.ch.size(); ++i)
            if ((int)root.ch[i].verts.size() >= 2) { idx = i; break; }
        if (idx >= 0) {
            i64 tot = weight_of(D, (1u << n) - 1u);
            for (int u : root.ch[idx].verts) D.w[u] += tot / (int)root.ch[idx].verts.size() + 1;
        }
    }
    return D;
}

void enum_is_rec(const Digraph &D, int idx, u32 cur, u32 avail, vector<u32> &res) {
    res.push_back(cur);
    for (int v = idx; v < D.n; ++v) {
        if (avail & (1u << v)) {
            enum_is_rec(D, v + 1, cur | (1u << v), avail & ~D.und[v] & ~((1u << (v + 1)) - 1u), res);
        }
    }
}

Digraph induced(const Digraph &D, u32 mask, vector<int> &orig) {
    orig.clear();
    for (int u = 0; u < D.n; ++u) if (mask & (1u << u)) orig.push_back(u);
    int m = orig.size();
    Digraph H; H.n = m;
    H.out.assign(m, 0); H.in.assign(m, 0); H.und.assign(m, 0); H.w.assign(m, 0);
    for (int i = 0; i < m; ++i) {
        int u = orig[i];
        H.w[i] = D.w[u];
        for (int j = 0; j < m; ++j) {
            int v = orig[j];
            if (D.out[u] & (1u << v)) { H.out[i] |= (1u << j); H.in[j] |= (1u << i); }
            if (D.und[u] & (1u << v)) H.und[i] |= (1u << j);
        }
    }
    return H;
}

int main() {
    int total_tested = 0;
    int max_is_not_qk = 0;
    int plain_fail = 0;
    int wh_wlqk_fail = 0;
    int wh_is_fail = 0;
    int caseB_count = 0;
    int caseB_wh_in_D1 = 0;
    int caseB_wh_in_V2 = 0;
    int caseB_only_in_V2 = 0;
    int caseB_only_in_D1 = 0;
    int thm22_plain_any_part_fail = 0;
    double worst_plain_ratio = 1.0;

    for (int trial = 0; trial < 3000; ++trial) {
        int n = 6 + (trial % 6);
        bool allow_digons = (trial % 2 == 1);
        bool heavy = (trial % 3 != 0);
        CotreeNode root;
        Digraph D = gen_cograph_join(n, allow_digons, heavy, root);
        i64 totW = weight_of(D, (1u << n) - 1u);
        if (totW == 0) continue;
        total_tested++;

        vector<u32> all_is;
        enum_is_rec(D, 0, 0, (1u << n) - 1u, all_is);

        u32 best_is = 0;
        pair<i64, int> best_is_val = {-1, -1};
        i64 best_qk_cov = -1;
        bool has_wh_wlqk = false;
        bool has_wh_is = false;

        int heavy_idx = -1;
        for (int i = 0; i < (int)root.ch.size(); ++i) {
            if ((int)root.ch[i].verts.size() >= 2) {
                u32 pm = 0; for (int v : root.ch[i].verts) pm |= (1u << v);
                if (2 * weight_of(D, pm) > totW) { heavy_idx = i; break; }
            }
        }
        u32 heavy_mask = 0;
        if (heavy_idx >= 0) {
            caseB_count++;
            for (int v : root.ch[heavy_idx].verts) heavy_mask |= (1u << v);
        }
        bool cb_in_d1 = false, cb_in_v2 = false;

        for (u32 S : all_is) {
            if (S == 0) continue;
            u32 C = closed_out(D, S);
            i64 cw = weight_of(D, C);
            pair<i64, int> val = {cw, __builtin_popcount(C)};
            if (val > best_is_val) { best_is_val = val; best_is = S; }
            bool qk = is_qk(D, S);
            if (qk && cw > best_qk_cov) best_qk_cov = cw;
            if (2 * cw >= totW) {
                if (!has_wh_is || (qk && !has_wh_wlqk) || (heavy_idx >= 0 && qk && (!cb_in_d1 || !cb_in_v2))) {
                    bool wh = satisfies_wh(D, S);
                    if (wh) {
                        has_wh_is = true;
                        if (qk) {
                            has_wh_wlqk = true;
                            if (heavy_idx >= 0) {
                                if ((S & heavy_mask) == S) cb_in_d1 = true;
                                else cb_in_v2 = true;
                            }
                        }
                    }
                }
            }
        }

        if (!is_qk(D, best_is)) max_is_not_qk++;
        double ratio = (double)best_qk_cov / (double)totW;
        if (ratio < worst_plain_ratio) worst_plain_ratio = ratio;
        if (2 * best_qk_cov < totW) plain_fail++;
        if (!has_wh_wlqk) wh_wlqk_fail++;
        if (!has_wh_is) wh_is_fail++;
        if (heavy_idx >= 0) {
            if (cb_in_d1) caseB_wh_in_D1++;
            if (cb_in_v2) caseB_wh_in_V2++;
            if (cb_in_v2 && !cb_in_d1) caseB_only_in_V2++;
            if (cb_in_d1 && !cb_in_v2) caseB_only_in_D1++;
        }

        bool thm22_any_ok = false;
        for (int pi = 0; pi < (int)root.ch.size() && !thm22_any_ok; ++pi) {
            u32 pm = 0; for (int v : root.ch[pi].verts) pm |= (1u << v);
            vector<int> orig;
            Digraph Di = induced(D, pm, orig);
            i64 wDi = weight_of(D, pm);
            vector<u32> is_di;
            enum_is_rec(Di, 0, 0, (1u << Di.n) - 1u, is_di);
            for (u32 q : is_di) {
                if (q == 0 || !is_qk(Di, q)) continue;
                u32 ci_loc = closed_out(Di, q);
                if (2 * weight_of(Di, ci_loc) < wDi) continue;
                u32 q_glob = 0, ci_glob = 0;
                for (int j = 0; j < Di.n; ++j) {
                    if (q & (1u << j)) q_glob |= (1u << orig[j]);
                    if (ci_loc & (1u << j)) ci_glob |= (1u << orig[j]);
                }
                u32 out_ci = closed_out(D, ci_glob);
                u32 zi = (((1u << n) - 1u) ^ pm) & ~out_ci;
                if (zi == 0) {
                    if (2 * weight_of(D, closed_out(D, q_glob)) >= totW) { thm22_any_ok = true; break; }
                } else {
                    if (2 * weight_of(D, ci_glob) + weight_of(D, zi) >= totW) { thm22_any_ok = true; break; }
                }
            }
        }
        if (!thm22_any_ok) thm22_plain_any_part_fail++;
    }

    cout << "total_tested=" << total_tested << "\n";
    cout << "plain_fail=" << plain_fail << " worst_plain_ratio=" << fixed << setprecision(5) << worst_plain_ratio << "\n";
    cout << "wh_wlqk_fail=" << wh_wlqk_fail << " wh_is_fail=" << wh_is_fail << "\n";
    cout << "max_is_not_qk=" << max_is_not_qk << "\n";
    cout << "thm22_plain_any_part_LB_fail=" << thm22_plain_any_part_fail << "\n";
    cout << "caseB_count=" << caseB_count << " in_D1=" << caseB_wh_in_D1 << " in_V2=" << caseB_wh_in_V2
         << " only_D1=" << caseB_only_in_D1 << " only_V2=" << caseB_only_in_V2 << "\n";
    return 0;
}
