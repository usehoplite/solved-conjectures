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
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1; }
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
};

void enum_all_qks(const Digraph& D, vector<uint64_t>& qks, int limit = 10000) {
    qks.clear();
    uint64_t full = (D.n == 64 ? ~0ULL : ((1ULL << D.n) - 1));
    vector<uint64_t> n2in(D.n, 0);
    for (int v = 0; v < D.n; ++v) {
        uint64_t s = (1ULL << v) | D.in[v];
        uint64_t t = D.in[v];
        while (t) { int w = __builtin_ctzll(t); t &= t - 1; s |= D.in[w]; }
        n2in[v] = s;
    }
    function<void(uint64_t, uint64_t, uint64_t)> dfs = [&](uint64_t cur, uint64_t avail, uint64_t dom2) {
        if ((int)qks.size() >= limit) return;
        if (dom2 == full) qks.push_back(cur);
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
                while (o) { int w = __builtin_ctzll(o); o &= o - 1; d2 |= D.out[w]; }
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
                if (e.cap > 0 && level[e.to] < 0) { level[e.to] = level[u] + 1; q.push(e.to); }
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
                if (tr > 0) { e.cap -= tr; g[e.to][e.rev].cap += tr; return tr; }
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
    while (t) { int u = __builtin_ctzll(t); t &= t - 1; d1 |= H.out[u]; }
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

// Greedy max-weight CL QK on H:
// Pick highest-weight vertex u in remaining V, recurse on V \ N^+[u], add u if no arc from Q' to u.
uint64_t greedy_maxw_cl(const Digraph& H, uint64_t rem, const vector<long long>& m) {
    if (rem == 0) return 0;
    int best_u = -1;
    long long best_w = -1;
    uint64_t t = rem;
    while (t) {
        int u = __builtin_ctzll(t);
        t &= t - 1;
        if (m[u] > best_w) { best_w = m[u]; best_u = u; }
    }
    uint64_t next_rem = rem & ~((1ULL << best_u) | H.out[best_u]);
    uint64_t q = greedy_maxw_cl(H, next_rem, m);
    if ((q & H.in[best_u]) == 0) q |= (1ULL << best_u);
    return q;
}

int main() {
    mt19937_64 rng(314159265);

    cout << "=== TEST A: Does greedy max-weight CL QK ALWAYS pass Weighted-Hall-WLQK? ===\n";
    int cl_fail = 0, cl_tested = 0;
    for (int tr = 0; tr < 20000; ++tr) {
        int n = 6 + (rng() % 9);
        Digraph H(n);
        for (int v = 0; v < n; ++v) {
            int u = rng() % (n - 1); if (u >= v) u++;
            H.add_arc(u, v);
        }
        for (int e = 0; e < n; ++e) {
            int u = rng() % n, v = rng() % n;
            if (u != v && !H.has_arc(v, u)) H.add_arc(u, v);
        }
        vector<long long> m(n);
        for (int i = 0; i < n; ++i) m[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 10);
        uint64_t q_cl = greedy_maxw_cl(H, (1ULL << n) - 1, m);
        cl_tested++;
        if (hplus_deficiency(H, q_cl, m) > 0) {
            cl_fail++;
            if (cl_fail == 1) {
                cout << "  Greedy max-w CL FAILS Weighted-Hall-WLQK at n=" << n << "!\n";
            }
        }
    }
    cout << "  Greedy max-w CL fails: " << cl_fail << " / " << cl_tested << "\n";

    cout << "\n=== TEST B: Deep SA on Weighted-Hall-WLQK(H, m) with ZERO-WEIGHT CONNECTORS (n=9..15) ===\n";
    for (int n : {9, 10, 11, 12, 13, 14, 15}) {
        int restarts = (n <= 12 ? 50 : 25);
        int steps = (n <= 12 ? 600 : 350);
        int best_pass = 1e9;
        Digraph best_H;
        vector<long long> best_m;
        uint64_t best_surv_q = 0;
        int best_tot = 0;

        for (int r = 0; r < restarts; ++r) {
            Digraph H(n);
            // Seed with disjoint C3s (some weight 0, some weight > 0) + sparse connectors
            for (int i = 0; i + 2 < n; i += 3) {
                H.add_arc(i, i+1); H.add_arc(i+1, i+2); H.add_arc(i+2, i);
            }
            for (int i = (n/3)*3; i < n; ++i) H.add_arc(i-1, i);
            for (int e = 0; e < n + 2; ++e) {
                int u = rng() % n, v = rng() % n;
                if (u != v && !H.has_arc(v, u)) H.add_arc(u, v);
            }
            vector<long long> m(n, 0);
            // First 3 vertices weight 0, rest non-zero
            for (int i = 3; i < n; ++i) m[i] = (rng() % 4 == 0) ? 0 : (1 + rng() % 10);

            auto eval = [&](const Digraph& G, const vector<long long>& w, int& pass_out, int& tot_out, uint64_t& sq) -> double {
                vector<uint64_t> qks;
                enum_all_qks(G, qks, 2500);
                tot_out = qks.size();
                if (tot_out == 0 || tot_out >= 2500) { pass_out = 9999; return 2.0; }
                int pass = 0;
                sq = 0;
                for (uint64_t q : qks) {
                    if (hplus_deficiency(G, q, w) == 0) { pass++; sq = q; }
                }
                pass_out = pass;
                return (double)pass / tot_out;
            };

            int cp, ct; uint64_t csq;
            double cur = eval(H, m, cp, ct, csq);
            for (int st = 0; st < steps; ++st) {
                Digraph H2 = H;
                vector<long long> m2 = m;
                if (rng() % 2 == 0) {
                    int i = rng() % n;
                    int op = rng() % 4;
                    if (op == 0) m2[i] = 0;
                    else if (op == 1) m2[i] = 1 + rng() % 30;
                    else if (op == 2) m2[i] = max(0LL, m2[i] + (long long)(rng() % 7) - 3);
                    else m2[i] = min(200LL, m2[i] * 2 + 1);
                } else {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    if (H2.has_arc(u, v)) {
                        H2.del_arc(u, v);
                        if (!H2.is_source_free()) continue;
                    } else {
                        // Prefer oriented (no digon) 70% of the time
                        if (H2.has_arc(v, u) && (rng() % 10 < 7)) continue;
                        H2.add_arc(u, v);
                    }
                }
                int np, nt; uint64_t nsq;
                double nxt = eval(H2, m2, np, nt, nsq);
                if (np == 0 && nt < 2500) {
                    cout << "\n!!! WEIGHTED-HALL-WLQK COUNTEREXAMPLE FOUND AT n=" << n << " (qks=" << nt << ") !!!\n";
                    cout << "  weights:";
                    for (auto x : m2) cout << " " << x;
                    cout << "\n  out masks:";
                    for (auto x : H2.out) cout << " " << x;
                    cout << "\n";
                    return 0;
                }
                double temp = 0.12 * (1.0 - (double)st / steps) + 0.003;
                if (nxt <= cur || exp((cur - nxt) / temp) > (double)(rng() % 10000) / 10000.0) {
                    H = H2; m = m2; cur = nxt; cp = np; ct = nt; csq = nsq;
                    if (cp < best_pass || (cp == best_pass && ct > best_tot)) {
                        best_pass = cp; best_tot = ct; best_H = H; best_m = m; best_surv_q = csq;
                    }
                }
            }
        }
        cout << "  n=" << n << ": best_pass=" << best_pass << " / " << best_tot << " (surv Q mask=" << best_surv_q << "), CEs=0\n";
        if (n == 9 && best_pass == 1) {
            cout << "    [Dissect n=9 min_pass=1] weights:";
            for (auto x : best_m) cout << " " << x;
            cout << " | out:";
            for (auto x : best_H.out) cout << " " << x;
            cout << "\n";
        }
    }
    return 0;
}
