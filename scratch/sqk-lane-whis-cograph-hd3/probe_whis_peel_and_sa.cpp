#include <bits/stdc++.h>
using namespace std;

// Exact integer Dinic max-flow for weighted Hall check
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
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                long long tr = dfs(e.to, t, min(pushed, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    g[e.to][e.rev].cap += tr;
                    return tr;
                }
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

// Check Weighted-Hall condition for covered mask C (subsets of V\C matched into C along U(H))
bool check_wh_mask(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return true;
    int S = n, T = n + 1;
    Dinic d(n + 2);
    long long need = 0;
    const long long INF = (long long)1e15;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            if (m[u] > 0) {
                d.add_edge(S, u, m[u]);
                need += m[u];
                uint32_t nbrs = adjU[u] & C;
                while (nbrs) {
                    int v = __builtin_ctz(nbrs);
                    nbrs &= nbrs - 1;
                    d.add_edge(u, v, INF);
                }
            }
        } else {
            if (m[u] > 0) d.add_edge(u, T, m[u]);
        }
    }
    if (need == 0) return true;
    return d.max_flow(S, T) == need;
}

// Check 1-vertex peel condition: exists v s.t. MaxFlow(R(v) -> N^+[v]) == m(R(v))
bool has_1vertex_peel(int n, const vector<uint32_t>& out, const vector<uint32_t>& in,
                      const vector<uint32_t>& adjU, const vector<long long>& m) {
    for (int v = 0; v < n; ++v) {
        uint32_t Np = out[v] | (1u << v);
        uint32_t R = in[v] & ~Np;
        if (R == 0) return true;
        int S = n, T = n + 1;
        Dinic d(n + 2);
        long long need = 0;
        const long long INF = (long long)1e15;
        for (int u = 0; u < n; ++u) {
            if (R & (1u << u)) {
                if (m[u] > 0) {
                    d.add_edge(S, u, m[u]);
                    need += m[u];
                    uint32_t nbrs = adjU[u] & Np;
                    while (nbrs) {
                        int w = __builtin_ctz(nbrs);
                        nbrs &= nbrs - 1;
                        d.add_edge(u, w, INF);
                    }
                }
            } else if (Np & (1u << u)) {
                if (m[u] > 0) d.add_edge(u, T, m[u]);
            }
        }
        if (need == 0 || d.max_flow(S, T) == need) return true;
    }
    return false;
}

// Count how many independent sets satisfy Weighted-Hall-IS(H, m)
int count_wh_is(int n, const vector<uint32_t>& out, const vector<uint32_t>& adjU,
                const vector<long long>& m, int stop_at = 1000000) {
    int cnt = 0;
    function<void(int, uint32_t, uint32_t, uint32_t)> dfs = [&](int idx, uint32_t S, uint32_t forbid, uint32_t cov) {
        if (cnt >= stop_at) return;
        if (idx == n) {
            if (S != 0 && check_wh_mask(n, adjU, m, cov)) cnt++;
            return;
        }
        if (!(forbid & (1u << idx))) {
            dfs(idx + 1, S | (1u << idx), forbid | adjU[idx] | (1u << idx), cov | out[idx] | (1u << idx));
            if (cnt >= stop_at) return;
        }
        dfs(idx + 1, S, forbid, cov);
    };
    dfs(0, 0, 0, 0);
    return cnt;
}

int main() {
    mt19937_64 rng(42);

    // Part 1: Verify K_{4,4} 2-regular orientation fails 1-vertex peel
    {
        int n = 8;
        vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) {
                int u = i, v = 4 + j;
                if (j == i || j == (i + 1) % 4) {
                    out[u] |= (1u << v); in[v] |= (1u << u);
                } else {
                    out[v] |= (1u << u); in[u] |= (1u << v);
                }
                adjU[u] |= (1u << v); adjU[v] |= (1u << u);
            }
        }
        vector<long long> m(n, 1);
        cout << "[K_{4,4} 2-reg, m=1] has_1vertex_peel=" << has_1vertex_peel(n, out, in, adjU, m)
             << " wh_is_cnt=" << count_wh_is(n, out, adjU, m, 10) << "\n";
    }

    // Check smallest n where 1-vertex peel fails (with general weights!)
    for (int n = 3; n <= 8; ++n) {
        int peel_fails = 0, wh_fails = 0;
        bool printed = false;
        for (int it = 0; it < 3000; ++it) {
            vector<uint32_t> out(n, 0), in(n, 0), adjU(n, 0);
            double p = 0.25 + 0.5 * (it % 5) / 4.0;
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    double r = uniform_real_distribution<double>(0, 1)(rng);
                    if (r < p) {
                        if (rng() & 1) { out[u] |= (1u << v); in[v] |= (1u << u); }
                        else { out[v] |= (1u << u); in[u] |= (1u << v); }
                        adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                    }
                }
            vector<long long> m(n);
            for (int u = 0; u < n; ++u) {
                int t = rng() % 4;
                m[u] = (t == 0 ? 1 : t == 1 ? 10 : t == 2 ? 100 : 1000);
            }
            if (!has_1vertex_peel(n, out, in, adjU, m)) {
                peel_fails++;
                if (!printed) {
                    printed = true;
                    cout << "  Sample peel_fail n=" << n << " m=[";
                    for (int i = 0; i < n; ++i) cout << m[i] << (i+1<n?",":"");
                    cout << "] arcs=[";
                    bool f = true;
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if (out[u] & (1u << v)) { if (!f) cout << ","; f = false; cout << "(" << u << "," << v << ")"; }
                    cout << "]\n";
                }
                if (count_wh_is(n, out, adjU, m, 1) == 0) wh_fails++;
            }
        }
        cout << "[Random n=" << n << "] peel_fails=" << peel_fails << "/3000 wh_fails=" << wh_fails << "\n";
    }

    // Part 2: Adversarial SA attacking Weighted-Hall-IS directly
    auto run_sa = [&](const string& name, int n, const vector<pair<int,int>>& fixed_edges, int steps) {
        vector<uint32_t> out(n, 0), adjU(n, 0);
        vector<long long> m(n, 1);
        vector<pair<int,int>> edges = fixed_edges;
        bool free_graph = edges.empty();
        if (free_graph) {
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if ((rng() % 100) < 40) {
                        adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                        if (rng() & 1) out[u] |= (1u << v); else out[v] |= (1u << u);
                    }
        } else {
            for (auto [u, v] : edges) {
                adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                if (rng() & 1) out[u] |= (1u << v); else out[v] |= (1u << u);
            }
        }
        static const long long WPOOL[6] = {1, 2, 5, 10, 100, 1000};
        for (int u = 0; u < n; ++u) m[u] = WPOOL[rng() % 6];

        int cur = count_wh_is(n, out, adjU, m, 200);
        int best = cur;
        int ce = 0;
        for (int st = 0; st < steps; ++st) {
            auto out_bak = out;
            auto adj_bak = adjU;
            auto m_bak = m;

            int mv = rng() % (free_graph ? 3 : 2);
            if (mv == 0) {
                if (!free_graph) {
                    auto [u, v] = edges[rng() % edges.size()];
                    if (out[u] & (1u << v)) { out[u] &= ~(1u << v); out[v] |= (1u << u); }
                    else { out[v] &= ~(1u << u); out[u] |= (1u << v); }
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u != v) {
                        if (adjU[u] & (1u << v)) {
                            if (out[u] & (1u << v)) { out[u] &= ~(1u << v); out[v] |= (1u << u); }
                            else { out[v] &= ~(1u << u); out[u] |= (1u << v); }
                        } else {
                            adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                            out[u] |= (1u << v);
                        }
                    }
                }
            } else if (mv == 1) {
                int u = rng() % n;
                m[u] = WPOOL[rng() % 6];
            } else {
                int u = rng() % n, v = rng() % n;
                if (u != v) {
                    if (adjU[u] & (1u << v)) {
                        adjU[u] &= ~(1u << v); adjU[v] &= ~(1u << u);
                        out[u] &= ~(1u << v); out[v] &= ~(1u << u);
                    } else {
                        adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                        out[u] |= (1u << v);
                    }
                }
            }

            int nxt = count_wh_is(n, out, adjU, m, 200);
            if (nxt == 0) {
                ce++;
                cout << "!!! COUNTEREXAMPLE TO Weighted-Hall-IS FOUND in " << name << " (n=" << n << ") !!!\n";
                cout << "m = [";
                for (int i = 0; i < n; ++i) cout << m[i] << (i + 1 < n ? "," : "");
                cout << "]\narcs = [";
                bool first = true;
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < n; ++v)
                        if (out[u] & (1u << v)) {
                            if (!first) cout << ",";
                            first = false;
                            cout << "(" << u << "," << v << ")";
                        }
                cout << "]\n";
                return;
            }
            if (nxt <= cur || (rng() % 100) < 5) {
                cur = nxt;
                best = min(best, cur);
            } else {
                out = out_bak; adjU = adj_bak; m = m_bak;
            }
        }
        cout << "[SA " << name << " n=" << n << "] steps=" << steps << " min_wh_is=" << best << " ce=" << ce << "\n";
    };

    vector<pair<int,int>> petersen = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    vector<pair<int,int>> grotzsch;
    for (int i = 0; i < 5; ++i) grotzsch.push_back({i, (i + 1) % 5});
    for (int i = 0; i < 5; ++i) {
        grotzsch.push_back({5 + i, (i + 1) % 5});
        grotzsch.push_back({5 + i, (i + 4) % 5});
        grotzsch.push_back({5 + i, 10});
    }
    vector<pair<int,int>> myc_k4;
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j) myc_k4.push_back({i, j});
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) if (i != j) myc_k4.push_back({4 + i, j});
        myc_k4.push_back({4 + i, 8});
    }
    vector<pair<int,int>> c5_blow;
    for (int i = 0; i < 5; ++i) {
        int ni = (i + 1) % 5;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                c5_blow.push_back({2*i + a, 2*ni + b});
    }

    run_sa("Petersen", 10, petersen, 4000);
    run_sa("Grotzsch", 11, grotzsch, 4000);
    run_sa("Mycielski(K4)", 9, myc_k4, 4000);
    run_sa("C5_blowup", 10, c5_blow, 4000);
    for (int n : {6, 8, 10, 12}) {
        run_sa("FreeGraph", n, {}, 3000);
    }
    return 0;
}
