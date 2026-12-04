#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in, undir;
    Digraph(int n_=0) : n(n_), out(n_, 0), in(n_, 0), undir(n_, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
        undir[u] |= (1ULL << v);
        undir[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
        if (!((out[v] >> u) & 1)) {
            undir[u] &= ~(1ULL << v);
            undir[v] &= ~(1ULL << u);
        }
    }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

void enum_all_qks(const Digraph& D, vector<uint64_t>& qks, int limit = 200000) {
    qks.clear();
    uint64_t full = (1ULL << D.n) - 1;
    vector<uint64_t> n2in(D.n, 0);
    for (int v = 0; v < D.n; ++v) {
        uint64_t s = (1ULL << v) | D.in[v];
        uint64_t t = D.in[v];
        while (t) {
            int w = __builtin_ctzll(t);
            t &= t - 1;
            s |= D.in[w];
        }
        n2in[v] = s;
    }
    function<void(uint64_t, uint64_t, uint64_t)> dfs = [&](uint64_t cur, uint64_t avail, uint64_t dom2) {
        if ((int)qks.size() >= limit) return;
        if (dom2 == full) {
            qks.push_back(cur);
        }
        if (avail == 0) return;
        uint64_t undom = full ^ dom2;
        if (undom) {
            int best_v = -1, best_deg = 100;
            uint64_t t = undom;
            while (t) {
                int v = __builtin_ctzll(t);
                t &= t - 1;
                uint64_t cands = n2in[v] & avail;
                int c = __builtin_popcountll(cands);
                if (c == 0) return;
                if (c < best_deg) { best_deg = c; best_v = v; }
            }
            uint64_t cands = n2in[best_v] & avail;
            uint64_t cur_avail = avail;
            while (cands) {
                int u = __builtin_ctzll(cands);
                cands &= cands - 1;
                cur_avail &= ~(1ULL << u);
                uint64_t next_avail = cur_avail & ~(D.out[u] | D.in[u]);
                uint64_t d2 = dom2 | (1ULL << u) | D.out[u];
                uint64_t o = D.out[u];
                while (o) {
                    int w = __builtin_ctzll(o);
                    o &= o - 1;
                    d2 |= D.out[w];
                }
                dfs(cur | (1ULL << u), next_avail, d2);
            }
        } else {
            int u = __builtin_ctzll(avail);
            uint64_t rest = avail & ~(1ULL << u);
            dfs(cur | (1ULL << u), rest & ~(D.out[u] | D.in[u]), dom2);
            dfs(cur, rest, dom2);
        }
    };
    dfs(0, full, 0);
}

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    vector<vector<Edge>> g;
    vector<int> level, ptr;
    Dinic(int n) : g(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        g[u].push_back({v, (int)g[v].size(), cap});
        g[v].push_back({u, (int)g[u].size()-1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto& e : g[u]) {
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
        for (int& cid = ptr[u]; cid < (int)g[u].size(); ++cid) {
            auto& e = g[u][cid];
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
            while (long long pushed = dfs(s, t, 1e18)) flow += pushed;
        }
        return flow;
    }
};

long long hplus_deficiency(const Digraph& H, uint64_t qh, const vector<long long>& m) {
    uint64_t d1 = qh;
    uint64_t t = qh;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        d1 |= H.out[u];
    }
    int n = H.n;
    int S = n, T = n + 1;
    Dinic dinic(n + 2);
    long long need = 0;
    for (int u = 0; u < n; ++u) {
        if (!((d1 >> u) & 1)) {
            if (m[u] > 0) {
                dinic.add_edge(S, u, m[u]);
                need += m[u];
                uint64_t nb = H.undir[u] & d1;
                while (nb) {
                    int v = __builtin_ctzll(nb);
                    nb &= nb - 1;
                    if (m[v] > 0) dinic.add_edge(u, v, 1e15);
                }
            }
        } else {
            if (m[u] > 0) dinic.add_edge(u, T, m[u]);
        }
    }
    if (need == 0) return 0;
    return need - dinic.max_flow(S, T);
}

// Returns (num_passing_qks, min_deficiency)
pair<int, long long> eval_hplus(const Digraph& H, const vector<uint64_t>& qks, const vector<long long>& m) {
    int pass = 0;
    long long best = 1e18;
    for (uint64_t qh : qks) {
        long long d = hplus_deficiency(H, qh, m);
        if (d == 0) pass++;
        if (d < best) best = d;
    }
    return {pass, best};
}

int main() {
    mt19937_64 rng(20261204);
    cout << "=== ATTACK 1: Weighted Sink-Bag Cores H^+(m) for Hd3_any ===\n";

    int total_H = 0, total_ce = 0;
    for (int n = 5; n <= 12; ++n) {
        int trials = (n <= 8 ? 3000 : (n <= 10 ? 1200 : 400));
        int hits_n = 0;
        for (int tr = 0; tr < trials; ++tr) {
            Digraph H(n);
            bool allow_digon = (tr % 3 == 0);
            double p = 0.08 + 0.25 * (tr % 5) / 4.0;
            for (int v = 0; v < n; ++v) {
                int u = rng() % (n - 1);
                if (u >= v) u++;
                H.add_arc(u, v);
            }
            for (int u = 0; u < n; ++u) {
                for (int v = 0; v < n; ++v) {
                    if (u == v) continue;
                    if (!allow_digon && ((H.out[v] >> u) & 1)) continue;
                    if ((rng() % 1000) < (int)(p * 1000)) H.add_arc(u, v);
                }
            }
            vector<uint64_t> qks;
            enum_all_qks(H, qks, 50000);
            if (qks.empty()) continue;
            total_H++;

            vector<long long> m_eq(n, 1);
            auto [p_eq, d_eq] = eval_hplus(H, qks, m_eq);
            if (d_eq > 0) {
                cout << "!!! CE FOUND (EQUAL WEIGHTS) n=" << n << " qks=" << qks.size() << " min_def=" << d_eq << " !!!\n";
                cout << "  out masks:";
                for (int u = 0; u < n; ++u) cout << " " << H.out[u];
                cout << "\n";
                total_ce++; hits_n++;
                break;
            }
            for (int wt = 0; wt < 30; ++wt) {
                vector<long long> m(n, 0);
                for (int i = 0; i < n; ++i) {
                    if (wt < 15) m[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 7);
                    else m[i] = rng() % 2;
                }
                auto [pw, dw] = eval_hplus(H, qks, m);
                if (dw > 0) {
                    cout << "!!! CE FOUND (WEIGHTED) n=" << n << " qks=" << qks.size() << " min_def=" << dw << " !!!\n";
                    cout << "  weights:";
                    for (int i = 0; i < n; ++i) cout << " " << m[i];
                    cout << "\n  out masks:";
                    for (int u = 0; u < n; ++u) cout << " " << H.out[u];
                    cout << "\n";
                    total_ce++; hits_n++;
                    break;
                }
            }
            if (hits_n) break;
        }
        if (hits_n) break;
    }
    cout << "Random sparse H^+(m) tested: " << total_H << ", CEs: " << total_ce << "\n";
    return 0;
}
