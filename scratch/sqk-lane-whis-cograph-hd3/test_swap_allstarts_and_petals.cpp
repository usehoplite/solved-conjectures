#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : N(n), g(n), level(n), ptr(n) {}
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
            for (auto &e : g[u]) if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto &e = g[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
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
            while (long long pushed = dfs(s, t, (long long)4e18)) flow += pushed;
        }
        return flow;
    }
};

pair<bool, uint32_t> check_wh_with_violator(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return {true, 0};
    int S = n, T = n + 1;
    Dinic d(n + 2);
    long long need = 0;
    const long long INF = (long long)1e15;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            if (m[u] > 0) {
                d.add_edge(S, u, m[u]); need += m[u];
                uint32_t nbrs = adjU[u] & C;
                while (nbrs) { int v = __builtin_ctz(nbrs); nbrs &= nbrs - 1; d.add_edge(u, v, INF); }
            }
        } else if (m[u] > 0) d.add_edge(u, T, m[u]);
    }
    if (need == 0 || d.max_flow(S, T) == need) return {true, 0};
    vector<int> vis(n + 2, 0);
    queue<int> q;
    vis[S] = 1; q.push(S);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (auto &e : d.g[u]) if (e.cap > 0 && !vis[e.to]) { vis[e.to] = 1; q.push(e.to); }
    }
    uint32_t A = 0;
    for (int u = 0; u < n; ++u) if ((U & (1u << u)) && vis[u]) A |= (1u << u);
    return {false, A};
}

uint32_t lane56_is(int n, const vector<uint32_t>& out, const vector<uint32_t>& in,
                   const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t mask) {
    uint32_t S = 0;
    while (mask) {
        int best_v = -1; long long best_val = (long long)-4e18;
        uint32_t tmp = mask;
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t Np = (out[v] | (1u << v)) & mask;
            uint32_t R = (in[v] & ~Np) & mask;
            long long val = 0;
            for (int u = 0; u < n; ++u) {
                if (Np & (1u << u)) val += m[u];
                if (R & (1u << u)) val -= m[u];
            }
            if (val > best_val) { best_val = val; best_v = v; }
        }
        S |= (1u << best_v);
        mask &= ~(adjU[best_v] | (1u << best_v));
    }
    return S;
}

// Part 1: Test Hall-Violator Swap from EVERY maximal IS of 5,000 random digraphs (n=5..10)
// AND test minimal-violator swap (replace ONLY S \ B with lane56_is(A), NO extra extension vs WITH extension)
void test_all_starts(mt19937_64& rng) {
    static const long long W[5] = {1, 3, 10, 100, 1000};
    int total_starts = 0, cyc_ext = 0, cyc_noext = 0, max_st_ext = 0, max_st_noext = 0;
    bool printed_cyc = false;

    for (int it = 0; it < 3000; ++it) {
        int n = 5 + (it % 5); // 5..9
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if ((rng() % 100) < 45) {
                    adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                    if (rng() & 1) { out[u] |= (1u << v); in[v] |= (1u << u); }
                    else { out[v] |= (1u << u); in[u] |= (1u << v); }
                }
        vector<long long> m(n);
        for (int u = 0; u < n; ++u) m[u] = W[rng() % 5];
        uint32_t all = (1u << n) - 1u;

        // Enumerate all maximal ISs
        vector<uint32_t> mis;
        function<void(uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X) {
            if (P == 0 && X == 0) { mis.push_back(R); return; }
            uint32_t cand = P;
            while (cand) {
                int v = __builtin_ctz(cand); cand &= cand - 1;
                uint32_t nn = all & ~(adjU[v] | (1u << v));
                bk(R | (1u << v), P & nn, X & nn);
                P &= ~(1u << v); X |= (1u << v);
            }
        };
        bk(0, all, 0);

        for (uint32_t S0 : mis) {
            total_starts++;
            for (int mode = 0; mode < 2; ++mode) {
                uint32_t S = S0;
                set<uint32_t> seen;
                int st = 0;
                bool ok = false;
                while (st < 40) {
                    uint32_t cov = S, tmp = S;
                    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov |= out[u]; }
                    auto [pass, A] = check_wh_with_violator(n, adjU, m, cov);
                    if (pass) { ok = true; break; }
                    if (seen.count(S)) break;
                    seen.insert(S);
                    uint32_t NA = 0; tmp = A;
                    while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; NA |= adjU[u]; }
                    uint32_t B = NA & cov;
                    uint32_t I_A = lane56_is(n, out, in, adjU, m, A);
                    uint32_t S_new = (S & ~B) | I_A;
                    if (mode == 0) {
                        uint32_t forbid = S_new; tmp = S_new;
                        while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; forbid |= adjU[u]; }
                        S_new |= lane56_is(n, out, in, adjU, m, all & ~forbid);
                    }
                    S = S_new; st++;
                }
                if (mode == 0) {
                    if (ok) max_st_ext = max(max_st_ext, st);
                    else {
                        cyc_ext++;
                        if (!printed_cyc) {
                            printed_cyc = true;
                            cout << "  CYCLE (mode=ext) at n=" << n << " S0=" << S0 << " m=[";
                            for (int i = 0; i < n; ++i) cout << m[i] << (i+1<n?",":"");
                            cout << "] arcs=[";
                            bool f = true;
                            for (int a = 0; a < n; ++a) for (int b = 0; b < n; ++b) if (out[a] & (1u << b)) {
                                if (!f) cout << ","; f = false; cout << "(" << a << "," << b << ")";
                            }
                            cout << "]\n";
                        }
                    }
                } else {
                    if (ok) max_st_noext = max(max_st_noext, st);
                    else cyc_noext++;
                }
            }
        }
    }
    cout << "[All-MIS Starts n=5..9] total_starts=" << total_starts
         << " cyc_ext=" << cyc_ext << " (max_st=" << max_st_ext << ")"
         << " cyc_noext=" << cyc_noext << " (max_st=" << max_st_noext << ")\n";
}

// Part 2: Check T_k (n=3k+3) and explicit 2-KP Hd3_allmin gadget!
// Recall T_k (from Lane 49/54): hub directed C_3 (0->1->2->0)? No, T_3 has n=12:
// Check if a 2-KP digraph can fail Hd3_allmin by attaching k sink-leaves or 2-cycles to a shared bottleneck!
int max_bip_matching(int L, int R, const vector<uint32_t>& adjL) {
    vector<int> matchR(R, -1);
    int res = 0;
    for (int u = 0; u < L; ++u) {
        vector<int> vis(R, 0);
        function<bool(int)> dfs = [&](int x) -> bool {
            uint32_t m = adjL[x];
            while (m) {
                int y = __builtin_ctz(m); m &= m - 1;
                if (vis[y]) continue;
                vis[y] = 1;
                if (matchR[y] < 0 || dfs(matchR[y])) { matchR[y] = x; return true; }
            }
            return false;
        };
        if (dfs(u)) res++;
    }
    return res;
}

void test_2kp_sink_gadgets() {
    // Build a 2-KP digraph with a directed C_3 hub (0->1->2->0) + k petals!
    // In T_3 (n=12): 3 vertices in a hub + 3 petals of 3 vertices each:
    // Wait: for Hd2_allmin, T_3 (n=12) has:
    // Hub C_3: 0->1->2->0. To force 3 vertices q_1, q_2, q_3 into Q* with small B_2:
    // Each petal i has a_i -> b_i -> q_i, where a_i -> hub? Let's test k=4 petals with a shared vertex!
    // Actually, remember Lane 72 Prop 2.4 (14v bipartite witness where BOTH disjoint QKs fail Hd3!):
    // What was that 14v bipartite witness?!
    // Take a bipartite graph X u Y (|X|=|Y|=7) with a matching M, EXCEPT split into two sides connected by a thin bridge!
    // Wait: on a bipartite digraph, BOTH X and Y are out-kernels? No, if X is a QK of size 7, it's NOT a MINIMUM QK!
    // Let's check if ANY bipartite digraph of order n=12..20 can fail Hd3_allmin!
    mt19937_64 rng(777);
    int tested = 0, hd2_fails = 0, hd3_fails = 0;
    for (int it = 0; it < 2000; ++it) {
        int n = 12 + (it % 7); // 12..18
        int n1 = n / 2;
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        auto add = [&](int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); adjU[u] |= (1u << v); adjU[v] |= (1u << u); };
        // Start with alternating cycle of length 2*n1 (bipartite, source-free!)
        for (int i = 0; i < n1; ++i) {
            add(i, n1 + i);
            add(n1 + i, (i + 1) % n1);
        }
        if (n % 2 == 1) { add(0, n - 1); add(n - 1, n1); } // keep bipartite: n-1 in side 1
        // Add 2..8 random bipartite arcs (including sink-leaf attachments!)
        int extra = 2 + (rng() % 8);
        for (int e = 0; e < extra; ++e) {
            int u = rng() % n1, v = n1 + (rng() % (n - n1));
            if (rng() & 1) add(u, v); else add(v, u);
        }
        // Find min QKs
        vector<uint32_t> qks;
        uint32_t all = (1u << n) - 1u;
        function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t Q, uint32_t forbid, uint32_t cov1) {
            if (qks.size() >= 3000) return;
            if (idx == n) {
                if (!Q) return;
                uint32_t cov2 = cov1, tmp = cov1;
                while (tmp) { int u = __builtin_ctz(tmp); tmp &= tmp - 1; cov2 |= out[u]; }
                if (cov2 == all) qks.push_back(Q);
                return;
            }
            if (!(forbid & (1u << idx))) dfs(idx + 1, Q | (1u << idx), forbid | adjU[idx] | (1u << idx), cov1 | out[idx] | (1u << idx));
            dfs(idx + 1, Q, forbid, cov1);
        };
        dfs(0, 0, 0, 0);
        if (qks.empty() || qks.size() >= 3000) continue;
        tested++;
        int min_sz = 999;
        for (uint32_t Q : qks) min_sz = min(min_sz, __builtin_popcount(Q));
        auto calc_d = [&](int k) {
            vector<uint32_t> d(n);
            for (int i = 0; i < n; ++i) {
                uint32_t cur = 1u << i;
                for (int s = 0; s < k; ++s) { uint32_t nx = cur, t = cur; while (t) { int u = __builtin_ctz(t); t &= t - 1; nx |= adjU[u]; } cur = nx; }
                d[i] = cur;
            }
            return d;
        };
        auto d2 = calc_d(2), d3 = calc_d(3);
        auto pass_hd = [&](const vector<uint32_t>& dk, uint32_t Q) {
            vector<int> qv, rv;
            for (int i = 0; i < n; ++i) if (Q & (1u << i)) qv.push_back(i); else rv.push_back(i);
            vector<uint32_t> adjL(qv.size(), 0);
            for (int i = 0; i < (int)qv.size(); ++i)
                for (int j = 0; j < (int)rv.size(); ++j)
                    if (dk[qv[i]] & (1u << rv[j])) adjL[i] |= (1u << j);
            return max_bip_matching(qv.size(), rv.size(), adjL) == (int)qv.size();
        };
        for (uint32_t Q : qks) {
            if (__builtin_popcount(Q) == min_sz) {
                if (!pass_hd(d2, Q)) hd2_fails++;
                if (!pass_hd(d3, Q)) hd3_fails++;
            }
        }
    }
    cout << "[Bipartite sf n=12..18] tested=" << tested << " hd2_allmin_fails=" << hd2_fails
         << " hd3_allmin_fails=" << hd3_fails << "\n";
}

int main() {
    mt19937_64 rng(424242);
    test_all_starts(rng);
    test_2kp_sink_gadgets();
    return 0;
}
