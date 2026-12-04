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
    pair<u32, u32> get_min_max_A(int n, u32 U) {
        vector<int> vis(N, 0);
        queue<int> q;
        vis[n] = 1; q.push(n);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : G[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
        }
        u32 minA = 0;
        for (int u = 0; u < n; ++u) if ((U & (1u << u)) && vis[u]) minA |= (1u << u);

        vector<int> canT(N, 0);
        canT[n + 1] = 1; q.push(n + 1);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : G[u]) {
                if (G[e.to][e.rev].cap > 0 && !canT[e.to]) { canT[e.to] = 1; q.push(e.to); }
            }
        }
        u32 maxA = 0;
        for (int u = 0; u < n; ++u) if ((U & (1u << u)) && !canT[u]) maxA |= (1u << u);
        return {minA, maxA};
    }
};

u32 closed_out(const Digraph &D, u32 S) {
    u32 C = S, x = S;
    while (x) { int u = __builtin_ctz(x); x &= x - 1; C |= D.out[u]; }
    return C;
}

i64 weight_of(const Digraph &D, u32 mask) {
    i64 s = 0;
    while (mask) { int u = __builtin_ctz(mask); mask &= mask - 1; s += D.w[u]; }
    return s;
}

u32 det_lane56_maxdiff(const Digraph &D, u32 A) {
    u32 R = A, I = 0;
    while (R) {
        int best_v = -1;
        i64 best_diff = -((i64)4e18);
        u32 x = R;
        while (x) {
            int v = __builtin_ctz(x); x &= x - 1;
            u32 np = (D.out[v] | (1u << v)) & R;
            u32 nm = D.in[v] & R;
            i64 diff = weight_of(D, np) - weight_of(D, nm);
            if (diff > best_diff) {
                best_diff = diff;
                best_v = v;
            }
        }
        I |= (1u << best_v);
        R &= ~((1u << best_v) | D.und[best_v]);
    }
    return I;
}

pair<int, bool> run_det_maxdiff(const Digraph &D, u32 S, bool use_maxA, int max_steps = 40) {
    u32 all = (1u << D.n) - 1u;
    unordered_set<u32> seen;
    for (int step = 0; step < max_steps; ++step) {
        if (seen.count(S)) return {step, true};
        seen.insert(S);
        u32 C = closed_out(D, S);
        u32 U = all ^ C;
        i64 wU = weight_of(D, U);
        if (wU == 0) return {step, false};
        Dinic din(D.n + 2);
        int s = D.n, t = D.n + 1;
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
        i64 mf = din.max_flow(s, t);
        if (mf == wU) return {step, false};
        auto [minA, maxA] = din.get_min_max_A(D.n, U);
        u32 A = use_maxA ? maxA : minA;
        if (A == 0) return {step, false};
        u32 IA = det_lane56_maxdiff(D, A);
        u32 B = 0;
        u32 x = IA;
        while (x) { int u = __builtin_ctz(x); x &= x - 1; B |= (S & D.und[u]); }
        S = (S & ~B) | IA;
    }
    return {max_steps, true};
}

mt19937_64 rng(12345);

Digraph rand_digraph(int n, int dens_pct, bool allow_digons) {
    Digraph D; D.n = n;
    D.out.assign(n, 0); D.in.assign(n, 0); D.und.assign(n, 0); D.w.assign(n, 1);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if ((int)(rng() % 100) < dens_pct) {
                D.und[u] |= (1u << v); D.und[v] |= (1u << u);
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
    int mode = rng() % 3;
    for (int u = 0; u < n; ++u) {
        if (mode == 0) { int e = rng() % 5; i64 p = 1; while (e--) p *= 10; D.w[u] = p; }
        else if (mode == 1) D.w[u] = 1 + rng() % 100;
        else D.w[u] = 1 + (rng() % 5) * (rng() % 5) * (rng() % 20);
    }
    return D;
}

int main() {
    int cycles_minA = 0, cycles_maxA = 0;
    int max_steps_minA = 0, max_steps_maxA = 0;
    Digraph cyc_D; u32 cyc_S = 0; bool cyc_use_max = false;

    for (int trial = 0; trial < 20000; ++trial) {
        int n = 6 + (trial % 10);
        int dens = 40 + (trial % 5) * 12;
        bool dig = (trial % 3 == 0);
        Digraph D = rand_digraph(n, dens, dig);
        for (int s = 0; s < n; ++s) {
            u32 S0 = (1u << s);
            auto [st1, c1] = run_det_maxdiff(D, S0, false);
            if (st1 > max_steps_minA) max_steps_minA = st1;
            if (c1) { cycles_minA++; if (cyc_S == 0) { cyc_D = D; cyc_S = S0; cyc_use_max = false; } }

            auto [st2, c2] = run_det_maxdiff(D, S0, true);
            if (st2 > max_steps_maxA) max_steps_maxA = st2;
            if (c2) { cycles_maxA++; if (cyc_S == 0) { cyc_D = D; cyc_S = S0; cyc_use_max = true; } }
        }
    }
    cout << "Random 20k*n: cycles_minA=" << cycles_minA << " max_steps_minA=" << max_steps_minA
         << " | cycles_maxA=" << cycles_maxA << " max_steps_maxA=" << max_steps_maxA << "\n";

    int sa_evals = 0;
    int best_sa_steps = 0;
    for (int restart = 0; restart < 200 && cyc_S == 0; ++restart) {
        int n = 7 + (restart % 7);
        bool dig = (restart % 3 == 0);
        Digraph cur = rand_digraph(n, 60, dig);
        auto score_D = [&](const Digraph &D, bool &found_cyc, u32 &badS, bool &badMax) {
            int best = 0;
            for (int v = 0; v < D.n; ++v) {
                for (int um = 0; um < 2; ++um) {
                    auto [st, cyc] = run_det_maxdiff(D, 1u << v, um == 1, 25);
                    if (cyc) { found_cyc = true; badS = 1u << v; badMax = (um == 1); return 1000; }
                    if (st > best) best = st;
                }
            }
            return best;
        };
        bool fc = false, bm = false; u32 bs = 0;
        int cur_sc = score_D(cur, fc, bs, bm);
        if (fc) { cyc_D = cur; cyc_S = bs; cyc_use_max = bm; break; }
        for (int it = 0; it < 300; ++it) {
            sa_evals++;
            Digraph nxt = cur;
            int mut = rng() % 3;
            if (mut < 2) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int mode = rng() % (dig ? 4 : 3);
                nxt.out[u] &= ~(1u << v); nxt.in[v] &= ~(1u << u);
                nxt.out[v] &= ~(1u << u); nxt.in[u] &= ~(1u << v);
                nxt.und[u] &= ~(1u << v); nxt.und[v] &= ~(1u << u);
                if (mode == 1) { nxt.out[u] |= (1u << v); nxt.in[v] |= (1u << u); nxt.und[u] |= (1u << v); nxt.und[v] |= (1u << u); }
                else if (mode == 2) { nxt.out[v] |= (1u << u); nxt.in[u] |= (1u << v); nxt.und[u] |= (1u << v); nxt.und[v] |= (1u << u); }
                else if (mode == 3) {
                    nxt.out[u] |= (1u << v); nxt.in[v] |= (1u << u);
                    nxt.out[v] |= (1u << u); nxt.in[u] |= (1u << v);
                    nxt.und[u] |= (1u << v); nxt.und[v] |= (1u << u);
                }
            } else {
                int u = rng() % n;
                int e = rng() % 6;
                i64 p = 1; while (e--) p *= 10;
                if (rng() % 2) nxt.w[u] = p;
                else nxt.w[u] = 1 + rng() % 1000;
            }
            int nxt_sc = score_D(nxt, fc, bs, bm);
            if (fc) { cyc_D = nxt; cyc_S = bs; cyc_use_max = bm; break; }
            if (nxt_sc > best_sa_steps) best_sa_steps = nxt_sc;
            if (nxt_sc >= cur_sc || (rng() % 100 < 15)) { cur = nxt; cur_sc = nxt_sc; }
        }
    }
    cout << "SA evals=" << sa_evals << " best_sa_steps=" << best_sa_steps << " found_cyc=" << (cyc_S != 0) << "\n";
    if (cyc_S != 0) {
        cout << "CYCLE FOUND! n=" << cyc_D.n << " use_maxA=" << cyc_use_max << " start_mask=" << cyc_S << "\n";
        cout << "w:"; for (i64 x : cyc_D.w) cout << " " << x; cout << "\n";
        cout << "arcs:";
        for (int u = 0; u < cyc_D.n; ++u)
            for (int v = 0; v < cyc_D.n; ++v)
                if (cyc_D.out[u] & (1u << v)) cout << " " << u << "->" << v;
        cout << "\n";
    }
    return 0;
}
