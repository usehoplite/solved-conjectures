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

bool is_is(const Digraph &D, u32 S) {
    u32 x = S;
    while (x) { int u = __builtin_ctz(x); x &= x - 1; if (D.und[u] & S) return false; }
    return true;
}

bool is_qk(const Digraph &D, u32 S) {
    if (!is_is(D, S)) return false;
    u32 C = closed_out(D, S);
    return closed_out(D, C) == ((1u << D.n) - 1u);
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
            if (diff > best_diff) { best_diff = diff; best_v = v; }
        }
        I |= (1u << best_v);
        R &= ~((1u << best_v) | D.und[best_v]);
    }
    return I;
}

pair<int, bool> run_det_maxdiff(const Digraph &D, u32 S, bool use_maxA, int max_steps = 30) {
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
        if (din.max_flow(s, t) == wU) return {step, false};
        auto [minA, maxA] = din.get_min_max_A(D.n, U);
        u32 A = use_maxA ? maxA : minA;
        if (A == 0) return {step, false};
        u32 IA = det_lane56_maxdiff(D, A);
        u32 B = 0, x = IA;
        while (x) { int u = __builtin_ctz(x); x &= x - 1; B |= (S & D.und[u]); }
        S = (S & ~B) | IA;
    }
    return {max_steps, true};
}

mt19937_64 rng(777);

// Build C_3-symmetric digraph of size 3*b (block shift +b mod 3b)
Digraph rand_c3_sym(int b, bool allow_digons) {
    int n = 3 * b;
    Digraph D; D.n = n;
    D.out.assign(n, 0); D.in.assign(n, 0); D.und.assign(n, 0); D.w.assign(n, 1);
    auto add_arc = [&](int u, int v) {
        for (int r = 0; r < 3; ++r) {
            int uu = (u + r * b) % n, vv = (v + r * b) % n;
            D.out[uu] |= (1u << vv);
            D.in[vv] |= (1u << uu);
            D.und[uu] |= (1u << vv);
            D.und[vv] |= (1u << uu);
        }
    };
    // Within block 0
    for (int i = 0; i < b; ++i) {
        for (int j = i + 1; j < b; ++j) {
            int m = rng() % (allow_digons ? 5 : 4);
            if (m == 1) add_arc(i, j);
            else if (m == 2) add_arc(j, i);
            else if (m == 4) { add_arc(i, j); add_arc(j, i); }
        }
    }
    // Between block 0 and block 1 (covers all inter-block pairs by C3 symmetry)
    for (int i = 0; i < b; ++i) {
        for (int j = 0; j < b; ++j) {
            int m = rng() % (allow_digons ? 5 : 4);
            if (m == 1) add_arc(i, b + j);
            else if (m == 2) add_arc(b + j, i);
            else if (m == 4) { add_arc(i, b + j); add_arc(b + j, i); }
        }
    }
    // Weights symmetric across blocks
    for (int i = 0; i < b; ++i) {
        int e = rng() % 5;
        i64 p = 1; while (e--) p *= 10;
        i64 wt = (rng() % 2) ? p : (1 + rng() % 50);
        for (int r = 0; r < 3; ++r) D.w[i + r * b] = wt;
    }
    return D;
}

int main() {
    // PART 1: C3-symmetric hunt for det_lane56_maxdiff cycles (n = 6, 9, 12, 15)
    cout << "=== PART 1: C3-symmetric det_lane56_maxdiff cycle hunt ===\n";
    bool found = false;
    int max_st = 0;
    for (int b = 2; b <= 5 && !found; ++b) {
        int trials = (b <= 4 ? 30000 : 15000);
        for (int t = 0; t < trials && !found; ++t) {
            bool dig = (t % 3 == 0);
            Digraph D = rand_c3_sym(b, dig);
            for (int v = 0; v < b && !found; ++v) {
                for (int um = 0; um < 2 && !found; ++um) {
                    auto [st, cyc] = run_det_maxdiff(D, 1u << v, um == 1, 25);
                    if (st > max_st) max_st = st;
                    if (cyc) {
                        found = true;
                        cout << "FOUND C3-SYM CYCLE! n=" << D.n << " dig=" << dig << " use_maxA=" << um << " start={" << v << "}\n";
                        cout << "w:"; for (i64 x : D.w) cout << " " << x; cout << "\n";
                        cout << "arcs:";
                        for (int u = 0; u < D.n; ++u)
                            for (int x = 0; x < D.n; ++x)
                                if (D.out[u] & (1u << x)) cout << " " << u << "->" << x;
                        cout << "\n";
                    }
                }
            }
        }
    }
    if (!found) cout << "No C3-sym cycle found in random sweep (max_st=" << max_st << ")\n";

    // PART 2: Inspect alpha(H) <= 2 Weighted-Hall-IS (complement is triangle-free)
    cout << "\n=== PART 2: alpha(H) <= 2 Weighted-Hall-IS ===\n";
    int a2_tested = 0, a2_fail = 0;
    for (int t = 0; t < 5000; ++t) {
        int n = 6 + (t % 7); // 6..12
        bool dig = (t % 2 == 1);
        // Generate triangle-free complement by making it bipartite + random non-edges, or random triangle-free
        // Actually: take random complement edges keeping triangle-free!
        vector<u32> comp(n, 0);
        vector<pair<int,int>> pairs;
        for (int u = 0; u < n; ++u) for (int v = u + 1; v < n; ++v) pairs.push_back({u, v});
        shuffle(pairs.begin(), pairs.end(), rng);
        int target_ne = rng() % (pairs.size() + 1);
        int added = 0;
        for (auto [u, v] : pairs) {
            if (added >= target_ne) break;
            if ((comp[u] & comp[v]) == 0) {
                comp[u] |= (1u << v); comp[v] |= (1u << u);
                added++;
            }
        }
        Digraph D; D.n = n;
        D.out.assign(n, 0); D.in.assign(n, 0); D.und.assign(n, 0); D.w.assign(n, 1);
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if (!(comp[u] & (1u << v))) {
                    D.und[u] |= (1u << v); D.und[v] |= (1u << u);
                    int r = rng() % (dig ? 5 : 2);
                    if (r == 0 || r == 2) { D.out[u] |= (1u << v); D.in[v] |= (1u << u); }
                    else if (r == 1 || r == 3) { D.out[v] |= (1u << u); D.in[u] |= (1u << v); }
                    else {
                        D.out[u] |= (1u << v); D.in[v] |= (1u << u);
                        D.out[v] |= (1u << u); D.in[u] |= (1u << v);
                    }
                }
            }
        }
        for (int u = 0; u < n; ++u) {
            int e = rng() % 4; i64 p = 1; while (e--) p *= 10;
            D.w[u] = (rng() % 2) ? p : (1 + rng() % 100);
        }
        a2_tested++;
        // Check all IS (size 1 or 2)
        bool ok = false;
        auto check_S = [&](u32 S) {
            u32 all = (1u << n) - 1u;
            u32 C = closed_out(D, S);
            u32 U = all ^ C;
            i64 wU = weight_of(D, U);
            if (wU == 0) return true;
            if (weight_of(D, C) < wU) return false;
            Dinic din(n + 2);
            int s = n, tt = n + 1;
            for (int u = 0; u < n; ++u) {
                if (U & (1u << u)) {
                    din.add_edge(s, u, D.w[u]);
                    u32 nb = D.und[u] & C;
                    while (nb) { int v = __builtin_ctz(nb); nb &= nb - 1; din.add_edge(u, v, (i64)1e15); }
                } else din.add_edge(u, tt, D.w[u]);
            }
            return din.max_flow(s, tt) == wU;
        };
        for (int u = 0; u < n && !ok; ++u) if (check_S(1u << u)) ok = true;
        for (int u = 0; u < n && !ok; ++u)
            for (int v = u + 1; v < n && !ok; ++v)
                if (comp[u] & (1u << v))
                    if (check_S((1u << u) | (1u << v))) ok = true;
        if (!ok) a2_fail++;
    }
    cout << "a2_tested=" << a2_tested << " a2_wh_is_fail=" << a2_fail << "\n";
    return 0;
}
