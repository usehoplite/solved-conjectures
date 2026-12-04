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
    if (U == 0) return 2.0;
    const long long Q = 10000;
    long long lo = 0, hi = 20000;
    if (check_ratio(n, adjU, m, C, hi, Q)) return 2.0;
    while (lo < hi) {
        long long mid = (lo + hi + 1) / 2;
        if (check_ratio(n, adjU, m, C, mid, Q)) lo = mid;
        else hi = mid - 1;
    }
    return (double)lo / (double)Q;
}

tuple<double, uint32_t, int> eval_whis(int n, const vector<uint32_t>& out, const vector<uint32_t>& adjU,
                                       const vector<long long>& m) {
    double best_rho = -1.0;
    uint32_t best_S = 0;
    int cnt_pass = 0;

    uint32_t all = (1u << n) - 1u;
    function<void(uint32_t, uint32_t, uint32_t, uint32_t)> bk = [&](uint32_t R, uint32_t P, uint32_t X, uint32_t cov) {
        if (P == 0 && X == 0) {
            if (check_ratio(n, adjU, m, cov, 1, 1)) cnt_pass++;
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
    return {best_rho, best_S, cnt_pass};
}

int main() {
    mt19937_64 rng(20261204);

    auto run_rho_sa = [&](const string& name, int n, const vector<pair<int,int>>& fixed_edges, int steps) {
        vector<uint32_t> out(n, 0), adjU(n, 0);
        vector<long long> m(n, 1);
        bool free_graph = fixed_edges.empty();
        if (free_graph) {
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if ((rng() % 100) < 45) {
                        adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                        if (rng() & 1) out[u] |= (1u << v); else out[v] |= (1u << u);
                    }
        } else {
            for (auto [u, v] : fixed_edges) {
                adjU[u] |= (1u << v); adjU[v] |= (1u << u);
                if (rng() & 1) out[u] |= (1u << v); else out[v] |= (1u << u);
            }
        }
        for (int u = 0; u < n; ++u) m[u] = 1 + (rng() % 100);

        auto [cur_rho, cur_S, cur_pass] = eval_whis(n, out, adjU, m);
        double best_rho = cur_rho;
        int best_pass = cur_pass;
        vector<uint32_t> best_out = out, best_adj = adjU;
        vector<long long> best_m = m;

        for (int st = 0; st < steps; ++st) {
            auto out_bak = out;
            auto adj_bak = adjU;
            auto m_bak = m;

            int mv = rng() % (free_graph ? 4 : 3);
            if (mv == 0) {
                if (!free_graph) {
                    auto [u, v] = fixed_edges[rng() % fixed_edges.size()];
                    if (out[u] & (1u << v)) { out[u] &= ~(1u << v); out[v] |= (1u << u); }
                    else { out[v] &= ~(1u << u); out[u] |= (1u << v); }
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u != v && (adjU[u] & (1u << v))) {
                        if (out[u] & (1u << v)) { out[u] &= ~(1u << v); out[v] |= (1u << u); }
                        else { out[v] &= ~(1u << u); out[u] |= (1u << v); }
                    }
                }
            } else if (mv == 1) {
                int u = rng() % n;
                int mode = rng() % 3;
                if (mode == 0) m[u] = max(1LL, m[u] + (long long)(rng() % 21) - 10);
                else if (mode == 1) m[u] = max(1LL, (long long)(m[u] * (0.5 + (rng() % 150) / 100.0)));
                else m[u] = (rng() % 4 == 0 ? 1 : rng() % 4 == 1 ? 10 : rng() % 4 == 2 ? 100 : 1000);
                if (m[u] > 100000) m[u] = 100000;
            } else if (mv == 2 && !free_graph) {
                int u = rng() % n, v = rng() % n;
                m[u] = max(1LL, m[u] + (long long)(rng() % 11) - 5);
                m[v] = max(1LL, m[v] + (long long)(rng() % 11) - 5);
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

            auto [nxt_rho, nxt_S, nxt_pass] = eval_whis(n, out, adjU, m);
            if (nxt_pass == 0) {
                cout << "!!! COUNTEREXAMPLE TO Weighted-Hall-IS FOUND in " << name << " (n=" << n
                     << ") rho*=" << fixed << setprecision(5) << nxt_rho << " !!!\n";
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
            double temp = 0.05 * (1.0 - (double)st / steps) + 0.001;
            double delta = (nxt_rho - cur_rho) + 0.001 * (nxt_pass - cur_pass);
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / temp)) {
                cur_rho = nxt_rho; cur_pass = nxt_pass;
                if (cur_rho < best_rho || (cur_rho == best_rho && cur_pass < best_pass)) {
                    best_rho = cur_rho; best_pass = cur_pass;
                    best_out = out; best_adj = adjU; best_m = m;
                }
            } else {
                out = out_bak; adjU = adj_bak; m = m_bak;
            }
        }
        cout << "[rho-SA " << name << " n=" << n << "] steps=" << steps
             << " best_rho*=" << fixed << setprecision(4) << best_rho
             << " best_pass=" << best_pass << "\n";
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
    vector<pair<int,int>> comp_c7;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j)
            if ((j - i) != 1 && (j - i) != 6) comp_c7.push_back({i, j});
    vector<pair<int,int>> c5_blow;
    for (int i = 0; i < 5; ++i) {
        int ni = (i + 1) % 5;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                c5_blow.push_back({2*i + a, 2*ni + b});
    }
    vector<pair<int,int>> p7_bridge_p7;
    for (int b = 0; b < 2; ++b) {
        int off = b * 7;
        for (int i = 0; i < 7; ++i)
            for (int j = i + 1; j < 7; ++j) p7_bridge_p7.push_back({off + i, off + j});
    }
    p7_bridge_p7.push_back({0, 14});
    p7_bridge_p7.push_back({7, 14});

    run_rho_sa("comp_C7", 7, comp_c7, 3000);
    run_rho_sa("Petersen", 10, petersen, 3000);
    run_rho_sa("Grotzsch", 11, grotzsch, 3000);
    run_rho_sa("C5_blowup", 10, c5_blow, 3000);
    run_rho_sa("P7_bridge_P7", 15, p7_bridge_p7, 3000);
    for (int n : {7, 9, 11, 13}) {
        run_rho_sa("FreeGraph", n, {}, 3000);
    }
    return 0;
}
