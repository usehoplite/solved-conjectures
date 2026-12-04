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

mt19937_64 rng(55555);

// Build a fixed omega>=5 cograph skeleton: e.g. D1 bowtie D2 bowtie ... bowtie Dk
// For SA, fix the undirected cograph skeleton and mutate orientations + weights!
Digraph make_skeleton(int kind, vector<u32> &parts) {
    Digraph D;
    parts.clear();
    if (kind == 0) {
        // (K3 u K2) bowtie (K3 u K2) -> n=10, omega=6, k=2
        D.n = 10;
        parts = {0b0000011111u, 0b1111100000u};
        D.und.assign(10, 0);
        auto add_e = [&](int u, int v) { D.und[u] |= (1u << v); D.und[v] |= (1u << u); };
        // K3 on 0,1,2; K2 on 3,4; K3 on 5,6,7; K2 on 8,9
        for (int u : {0,1,2}) for (int v : {0,1,2}) if (u<v) add_e(u,v);
        add_e(3,4);
        for (int u : {5,6,7}) for (int v : {5,6,7}) if (u<v) add_e(u,v);
        add_e(8,9);
        for (int u = 0; u < 5; ++u) for (int v = 5; v < 10; ++v) add_e(u, v);
    } else if (kind == 1) {
        // (E2) bowtie (E2) bowtie (E2) bowtie (E2) bowtie (E2) -> K_{2,2,2,2,2}, n=10, omega=5, k=5
        D.n = 10;
        parts = {0b0000000011u, 0b0000001100u, 0b0000110000u, 0b0011000000u, 0b1100000000u};
        D.und.assign(10, 0);
        for (int u = 0; u < 10; ++u) for (int v = u + 1; v < 10; ++v)
            if (u / 2 != v / 2) { D.und[u] |= (1u << v); D.und[v] |= (1u << u); }
    } else {
        // (K3 u K3) bowtie K2 -> n=8, omega=5, k=2 (great for Case B!)
        D.n = 8;
        parts = {0b00111111u, 0b11000000u};
        D.und.assign(8, 0);
        auto add_e = [&](int u, int v) { D.und[u] |= (1u << v); D.und[v] |= (1u << u); };
        for (int u : {0,1,2}) for (int v : {0,1,2}) if (u<v) add_e(u,v);
        for (int u : {3,4,5}) for (int v : {3,4,5}) if (u<v) add_e(u,v);
        add_e(6,7);
        for (int u = 0; u < 6; ++u) for (int v = 6; v < 8; ++v) add_e(u, v);
    }
    D.out.assign(D.n, 0); D.in.assign(D.n, 0); D.w.assign(D.n, 10);
    for (int u = 0; u < D.n; ++u) for (int v = u + 1; v < D.n; ++v) if (D.und[u] & (1u << v)) {
        if (rng() % 2) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
        else { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
    }
    return D;
}

int main() {
    // Run SA on each skeleton minimizing best Plain WLQK ratio!
    for (int kind = 0; kind < 3; ++kind) {
        vector<u32> parts;
        double global_worst = 1.0;
        int thm22_fail = 0;
        int wh_wlqk_fail = 0;
        int evals = 0;
        for (int restart = 0; restart < 30; ++restart) {
            Digraph cur = make_skeleton(kind, parts);
            vector<u32> all_is;
            enum_is_rec(cur, 0, 0, (1u << cur.n) - 1u, all_is);
            auto eval_D = [&](const Digraph &D) {
                i64 totW = weight_of(D, (1u << D.n) - 1u);
                if (totW == 0) return 1.0;
                i64 best = 0;
                for (u32 S : all_is) {
                    if (S == 0 || !is_qk(D, S)) continue;
                    i64 cw = weight_of(D, closed_out(D, S));
                    if (cw > best) best = cw;
                }
                return (double)best / (double)totW;
            };
            double cur_val = eval_D(cur);
            for (int it = 0; it < 400; ++it) {
                evals++;
                Digraph nxt = cur;
                if (rng() % 3 < 2) {
                    // flip an edge
                    int u = rng() % cur.n, v = rng() % cur.n;
                    if (u == v || !(cur.und[u] & (1u << v))) continue;
                    int m = rng() % 2; // oriented (hardest for Plain WLQK!)
                    nxt.out[u] &= ~(1u << v); nxt.in[v] &= ~(1u << u);
                    nxt.out[v] &= ~(1u << u); nxt.in[u] &= ~(1u << v);
                    if (m == 0) { nxt.out[u] |= (1u << v); nxt.in[v] |= (1u << u); }
                    else { nxt.out[v] |= (1u << u); nxt.in[u] |= (1u << v); }
                } else {
                    int u = rng() % cur.n;
                    nxt.w[u] = 1 + rng() % 200;
                }
                double nv = eval_D(nxt);
                if (nv < global_worst) {
                    global_worst = nv;
                    // check WH-WLQK on this tight instance
                    bool ok_wh = false;
                    for (u32 S : all_is) if (S && is_qk(nxt, S) && satisfies_wh(nxt, S)) { ok_wh = true; break; }
                    if (!ok_wh) wh_wlqk_fail++;
                }
                if (nv <= cur_val || (rng() % 100 < 10)) { cur = nxt; cur_val = nv; }
            }
            // Check Thm 2.2 on final tight cur
            i64 totW = weight_of(cur, (1u << cur.n) - 1u);
            bool any_t22 = false;
            for (u32 pm : parts) {
                vector<int> orig;
                Digraph Di = induced(cur, pm, orig);
                vector<u32> is_di; enum_is_rec(Di, 0, 0, (1u << Di.n) - 1u, is_di);
                for (u32 q : is_di) {
                    if (q == 0 || !is_qk(Di, q)) continue;
                    u32 qg = 0, cg = 0, cl = closed_out(Di, q);
                    for (int j = 0; j < Di.n; ++j) {
                        if (q & (1u << j)) qg |= (1u << orig[j]);
                        if (cl & (1u << j)) cg |= (1u << orig[j]);
                    }
                    u32 zi = (((1u << cur.n) - 1u) ^ pm) & ~closed_out(cur, cg);
                    if (zi == 0) {
                        if (2 * weight_of(cur, closed_out(cur, qg)) >= totW) { any_t22 = true; break; }
                    } else {
                        vector<int> oz; Digraph Hz = induced(cur, zi, oz);
                        vector<u32> isz; enum_is_rec(Hz, 0, 0, (1u << Hz.n) - 1u, isz);
                        for (u32 qz : isz) {
                            if (qz == 0 || !is_qk(Hz, qz)) continue;
                            u32 qzg = 0; for (int j = 0; j < Hz.n; ++j) if (qz & (1u << j)) qzg |= (1u << oz[j]);
                            if (2 * weight_of(cur, closed_out(cur, qzg)) >= totW) { any_t22 = true; break; }
                        }
                        if (any_t22) break;
                    }
                }
                if (any_t22) break;
            }
            if (!any_t22) thm22_fail++;
        }
        cout << "kind=" << kind << " evals=" << evals << " worst_plain=" << fixed << setprecision(5) << global_worst
             << " wh_wlqk_fail=" << wh_wlqk_fail << " thm22_fail=" << thm22_fail << "/30\n";
    }
    return 0;
}
