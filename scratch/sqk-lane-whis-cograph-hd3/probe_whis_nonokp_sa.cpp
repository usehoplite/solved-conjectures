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

bool check_ratio(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C, long long P, long long Q) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return true;
    int S = n, T = n + 1;
    Dinic d(n + 2);
    long long need = 0;
    const long long INF = (long long)1e15;
    for (int u = 0; u < n; ++u) {
        if (U & (1u << u)) {
            if (m[u] > 0) {
                long long c = P * m[u];
                d.add_edge(S, u, c);
                need += c;
                uint32_t nbrs = adjU[u] & C;
                while (nbrs) {
                    int v = __builtin_ctz(nbrs);
                    nbrs &= nbrs - 1;
                    d.add_edge(u, v, INF);
                }
            }
        } else {
            if (m[u] > 0) d.add_edge(u, T, Q * m[u]);
        }
    }
    if (need == 0) return true;
    return d.max_flow(S, T) == need;
}

double compute_rho(int n, const vector<uint32_t>& adjU, const vector<long long>& m, uint32_t C) {
    uint32_t U = ((1u << n) - 1u) ^ C;
    if (U == 0) return 100.0;
    const long long Q = 10000;
    long long lo = 0, hi = 50000;
    if (check_ratio(n, adjU, m, C, hi, Q)) return 5.0;
    while (lo < hi) {
        long long mid = (lo + hi + 1) / 2;
        if (check_ratio(n, adjU, m, C, mid, Q)) lo = mid;
        else hi = mid - 1;
    }
    return (double)lo / (double)Q;
}

struct EvalRes {
    double rho_star;
    int ok_cnt;
    int pass_cnt;
    uint32_t best_S;
};

EvalRes eval_whis(int n, const vector<uint32_t>& out, const vector<uint32_t>& adjU,
                  const vector<long long>& m) {
    double best_rho = -1.0;
    uint32_t best_S = 0;
    int ok_cnt = 0, pass_cnt = 0;
    uint32_t all = (1u << n) - 1u;
    function<void(uint32_t, uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X, uint32_t cov) {
        if (P == 0 && X == 0) {
            if (cov == all) { ok_cnt++; pass_cnt++; best_rho = 100.0; best_S = R; return; }
            if (check_ratio(n, adjU, m, cov, 1, 1)) pass_cnt++;
            double r = compute_rho(n, adjU, m, cov);
            if (r > best_rho) { best_rho = r; best_S = R; }
            return;
        }
        uint32_t PX = P | X;
        int pivot = __builtin_ctz(PX);
        int best_deg = -1;
        uint32_t tmp = PX;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            int d = __builtin_popcount(P & ~(adjU[u] | (1u << u)));
            if (d > best_deg) { best_deg = d; pivot = u; }
        }
        uint32_t cand = P & (adjU[pivot] | (1u << pivot));
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            uint32_t non_nbr = all & ~(adjU[v] | (1u << v));
            bk(R | (1u << v), P & non_nbr, X & non_nbr, cov | out[v] | (1u << v));
            P &= ~(1u << v);
            X |= (1u << v);
        }
    };
    bk(0, all, 0, 0);
    return {best_rho, ok_cnt, pass_cnt, best_S};
}

int main() {
    mt19937_64 rng(777777);

    auto run_sa = [&](const string& name, int n, vector<uint32_t> out, vector<uint32_t> adjU,
                      bool free_edges, int steps) {
        vector<pair<int,int>> edges;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (adjU[u] & (1u << v)) edges.push_back({u, v});
        vector<long long> m(n, 100);
        for (int u = 0; u < n; ++u) m[u] = 1 + (rng() % 200);

        auto cur = eval_whis(n, out, adjU, m);
        double best_rho = cur.rho_star;
        int best_pass = cur.pass_cnt;
        auto best_out = out; auto best_m = m;
        int non_ok_evals = 0;

        for (int st = 0; st < steps; ++st) {
            auto out_bak = out; auto adj_bak = adjU; auto m_bak = m;
            int mv = rng() % (free_edges ? 4 : 3);
            if (mv == 0 && !edges.empty()) {
                auto [u, v] = edges[rng() % edges.size()];
                if (out[u] & (1u << v)) { out[u] &= ~(1u << v); out[v] |= (1u << u); }
                else { out[v] &= ~(1u << u); out[u] |= (1u << v); }
            } else if (mv == 1) {
                int u = rng() % n;
                int mode = rng() % 4;
                if (mode == 0) m[u] = max(1LL, m[u] + (long long)(rng() % 41) - 20);
                else if (mode == 1) m[u] = max(1LL, (long long)(m[u] * (0.3 + (rng() % 200) / 100.0)));
                else if (mode == 2) m[u] = (rng() % 5 == 0 ? 1 : rng() % 5 == 1 ? 10 : rng() % 5 == 2 ? 100 : rng() % 5 == 3 ? 1000 : 10000);
                else m[u] = 1 + (rng() % 50);
                if (m[u] > 100000) m[u] = 100000;
            } else if (mv == 2) {
                int u = rng() % n, v = rng() % n;
                m[u] = max(1LL, m[u] + (long long)(rng() % 21) - 10);
                m[v] = max(1LL, m[v] + (long long)(rng() % 21) - 10);
            } else if (free_edges) {
                int u = rng() % n, v = rng() % n;
                if (u != v) {
                    if (adjU[u] & (1u << v)) {
                        adjU[u] &= ~(1u << v); adjU[v] &= ~(1u << u);
                        out[u] &= ~(1u << v); out[v] &= ~(1u << u);
                    } else {
                        adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                        out[u] |= (1u << v);
                    }
                    edges.clear();
                    for (int a = 0; a < n; ++a)
                        for (int b = a + 1; b < n; ++b)
                            if (adjU[a] & (1u << b)) edges.push_back({a, b});
                }
            }

            auto nxt = eval_whis(n, out, adjU, m);
            if (nxt.ok_cnt == 0) non_ok_evals++;
            if (nxt.pass_cnt == 0) {
                cout << "!!! COUNTEREXAMPLE TO Weighted-Hall-IS FOUND in " << name << " (n=" << n
                     << ") rho*=" << fixed << setprecision(5) << nxt.rho_star << " !!!\n";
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
            auto score = [](const EvalRes& e) {
                return e.ok_cnt * 50.0 + e.rho_star + 0.002 * e.pass_cnt;
            };
            double d = score(nxt) - score(cur);
            double temp = 0.08 * (1.0 - (double)st / steps) + 0.002;
            if (d <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-d / temp)) {
                cur = nxt;
                if (cur.ok_cnt == 0 && (cur.rho_star < best_rho || (cur.rho_star == best_rho && cur.pass_cnt < best_pass))) {
                    best_rho = cur.rho_star; best_pass = cur.pass_cnt;
                    best_out = out; best_m = m;
                }
            } else {
                out = out_bak; adjU = adj_bak; m = m_bak;
                if (free_edges) {
                    edges.clear();
                    for (int a = 0; a < n; ++a)
                        for (int b = a + 1; b < n; ++b)
                            if (adjU[a] & (1u << b)) edges.push_back({a, b});
                }
            }
        }
        cout << "[nonOK-SA " << name << " n=" << n << "] non_ok_evals=" << non_ok_evals
             << "/" << steps << " best_rho*=" << fixed << setprecision(4) << best_rho
             << " best_pass=" << best_pass << "\n";
        if (best_rho < 1.05) {
            cout << "  TIGHT m=[";
            for (int i = 0; i < n; ++i) cout << best_m[i] << (i+1<n?",":"");
            cout << "] arcs=[";
            bool f = true;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (best_out[u] & (1u << v)) { if (!f) cout << ","; f = false; cout << "(" << u << "," << v << ")"; }
            cout << "]\n";
        }
    };

    // 1. C5 directed (5v, out-kernel-less!)
    {
        int n = 5;
        vector<uint32_t> out(n, 0), adjU(n, 0);
        for (int i = 0; i < 5; ++i) {
            int j = (i + 1) % 5;
            out[i] |= (1u << j); adjU[i] |= (1u << j); adjU[j] |= (1u << i);
        }
        run_sa("C5_dir", n, out, adjU, false, 3000);
    }
    // 2. Paley-7 (7v, out-kernel-less!)
    {
        int n = 7;
        vector<uint32_t> out(n, 0), adjU(n, 0);
        for (int i = 0; i < 7; ++i)
            for (int d : {1, 2, 4}) {
                int j = (i + d) % 7;
                out[i] |= (1u << j); adjU[i] |= (1u << j); adjU[j] |= (1u << i);
            }
        run_sa("Paley7", n, out, adjU, false, 3000);
    }
    // 3. C5-blowup (10v, K2 per vertex, directed C5 between bags)
    {
        int n = 10;
        vector<uint32_t> out(n, 0), adjU(n, 0);
        for (int i = 0; i < 5; ++i) {
            int ni = (i + 1) % 5;
            for (int a = 0; a < 2; ++a)
                for (int b = 0; b < 2; ++b) {
                    int u = 2*i + a, v = 2*ni + b;
                    out[u] |= (1u << v); adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                }
        }
        run_sa("C5_blow10", n, out, adjU, false, 4000);
    }
    // 4. Petersen (10v)
    {
        int n = 10;
        vector<pair<int,int>> es = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {5,7},{7,9},{9,6},{6,8},{8,5},
            {0,5},{1,6},{2,7},{3,8},{4,9}
        };
        vector<uint32_t> out(n, 0), adjU(n, 0);
        for (auto [u, v] : es) { out[u] |= (1u << v); adjU[u] |= (1u << v); adjU[v] |= (1u << u); }
        run_sa("Petersen10", n, out, adjU, false, 5000);
    }
    // 5. Grotzsch (11v)
    {
        int n = 11;
        vector<uint32_t> out(n, 0), adjU(n, 0);
        auto add = [&](int u, int v) { out[u] |= (1u << v); adjU[u] |= (1u << v); adjU[v] |= (1u << u); };
        for (int i = 0; i < 5; ++i) add(i, (i + 1) % 5);
        for (int i = 0; i < 5; ++i) {
            add(5 + i, (i + 1) % 5);
            add((i + 4) % 5, 5 + i);
            add(10, 5 + i);
        }
        run_sa("Grotzsch11", n, out, adjU, false, 5000);
    }
    // 6. FreeGraph starting from odd-cycle-rich non-OKP n=8, 10, 12
    for (int n : {8, 10, 12}) {
        vector<uint32_t> out(n, 0), adjU(n, 0);
        // Start with directed C_3s + random edges
        for (int i = 0; i < n; ++i) {
            int j = (i + 1) % n;
            out[i] |= (1u << j); adjU[i] |= (1u << j); adjU[j] |= (1u << i);
        }
        for (int u = 0; u < n; ++u)
            for (int v = u + 2; v < n; ++v)
                if ((rng() % 100) < 35) {
                    adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                    if (rng() & 1) out[u] |= (1u << v); else out[v] |= (1u << u);
                }
        run_sa("FreeNonOK", n, out, adjU, true, 4000);
    }
    return 0;
}
