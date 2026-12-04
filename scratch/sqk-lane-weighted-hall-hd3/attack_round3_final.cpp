#include <bits/stdc++.h>
using namespace std;

struct Dinic {
    struct Edge { int to, rev; long long cap; };
    int N;
    vector<vector<Edge>> G;
    vector<int> level, ptr;
    Dinic(int n) : N(n), G(n), level(n), ptr(n) {}
    void add_edge(int u, int v, long long cap) {
        G[u].push_back({v, (int)G[v].size(), cap});
        G[v].push_back({u, (int)G[u].size() - 1, 0});
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q;
        level[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (auto &e : G[u]) if (e.cap > 0 && level[e.to] < 0) {
                level[e.to] = level[u] + 1; q.push(e.to);
            }
        }
        return level[t] >= 0;
    }
    long long dfs(int u, int t, long long pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int &cid = ptr[u]; cid < (int)G[u].size(); ++cid) {
            auto &e = G[u][cid];
            if (level[e.to] != level[u] + 1 || e.cap == 0) continue;
            long long tr = dfs(e.to, t, min(pushed, e.cap));
            if (tr == 0) continue;
            e.cap -= tr; G[e.to][e.rev].cap += tr;
            return tr;
        }
        return 0;
    }
    long long max_flow(int s, int t) {
        long long flow = 0;
        while (bfs(s, t)) {
            fill(ptr.begin(), ptr.end(), 0);
            while (long long pushed = dfs(s, t, (1LL << 60))) flow += pushed;
        }
        return flow;
    }
};

struct Digraph {
    int n;
    vector<uint32_t> out, in, und;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0), und(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1u << v); in[v] |= (1u << u);
        und[u] |= (1u << v); und[v] |= (1u << u);
    }
    void set_arc(int u, int v, bool val) {
        if (u == v) return;
        if (val) out[u] |= (1u << v), in[v] |= (1u << u);
        else out[u] &= ~(1u << v), in[v] &= ~(1u << u);
        if (((out[u] >> v) & 1u) || ((out[v] >> u) & 1u)) {
            und[u] |= (1u << v); und[v] |= (1u << u);
        } else {
            und[u] &= ~(1u << v); und[v] &= ~(1u << u);
        }
    }
    uint32_t closed_out(uint32_t S) const {
        uint32_t res = S, x = S;
        while (x) { int u = __builtin_ctz(x); res |= out[u]; x &= x - 1; }
        return res;
    }
    uint32_t dist2_out(uint32_t S) const { return closed_out(closed_out(S)); }
    bool is_strictly_unblocked() const {
        for (int v = 0; v < n; ++v) {
            if (in[v] == 0) return false;
            if ((in[v] & ~dist2_out(1u << v)) != 0) return false;
        }
        return true;
    }
};

void enum_qks_rec(const Digraph &H, uint32_t cur, uint32_t avail, uint32_t covered2,
                  vector<uint32_t> &qks, int cap) {
    if ((int)qks.size() >= cap) return;
    uint32_t all = (1u << H.n) - 1;
    if (covered2 == all) qks.push_back(cur);
    uint32_t rem_uncov = all & ~covered2;
    if (rem_uncov) {
        if ((covered2 | H.dist2_out(avail)) != all) return;
        int best_cnt = 100; uint32_t best_mask = 0;
        uint32_t x = rem_uncov;
        while (x) {
            int v = __builtin_ctz(x); x &= x - 1;
            uint32_t in2 = H.in[v] | (1u << v);
            uint32_t y = H.in[v];
            while (y) { int w = __builtin_ctz(y); y &= y - 1; in2 |= H.in[w]; }
            uint32_t m = in2 & avail;
            int cnt = __builtin_popcount(m);
            if (cnt < best_cnt) { best_cnt = cnt; best_mask = m; }
        }
        if (best_cnt == 0) return;
        uint32_t avail2 = avail, z = best_mask;
        while (z) {
            int u = __builtin_ctz(z); z &= z - 1;
            avail2 &= ~(1u << u);
            enum_qks_rec(H, cur | (1u << u), avail2 & ~H.und[u],
                         covered2 | H.dist2_out(1u << u), qks, cap);
            if ((int)qks.size() >= cap) return;
        }
        return;
    }
    uint32_t cand = avail;
    while (cand) {
        int u = __builtin_ctz(cand); cand &= cand - 1;
        avail &= ~(1u << u);
        enum_qks_rec(H, cur | (1u << u), avail & ~H.und[u],
                     covered2 | H.dist2_out(1u << u), qks, cap);
        if ((int)qks.size() >= cap) return;
    }
}

vector<uint32_t> get_all_qks(const Digraph &H, int cap = 8000) {
    vector<uint32_t> qks;
    enum_qks_rec(H, 0, (1u << H.n) - 1, 0, qks, cap);
    return qks;
}

void enum_is(const Digraph &H, uint32_t cur, uint32_t avail, vector<uint32_t> &res, int cap) {
    if ((int)res.size() >= cap) return;
    res.push_back(cur);
    while (avail) {
        int u = __builtin_ctz(avail); avail &= avail - 1;
        enum_is(H, cur | (1u << u), avail & ~H.und[u], res, cap);
        if ((int)res.size() >= cap) return;
    }
}

long long wh_def(const Digraph &H, const vector<long long> &m, uint32_t S) {
    uint32_t cov = H.closed_out(S);
    uint32_t all = (1u << H.n) - 1;
    uint32_t unc = all & ~cov;
    long long m_unc = 0;
    for (int u = 0; u < H.n; ++u) if ((unc >> u) & 1u) m_unc += m[u];
    if (m_unc == 0) return 0;
    int s = H.n, t = H.n + 1;
    Dinic dinic(H.n + 2);
    const long long INF = (1LL << 50);
    for (int u = 0; u < H.n; ++u) {
        if (((unc >> u) & 1u) && m[u] > 0) {
            dinic.add_edge(s, u, m[u]);
            uint32_t nb = H.und[u] & cov;
            while (nb) {
                int c = __builtin_ctz(nb); nb &= nb - 1;
                if (m[c] > 0) dinic.add_edge(u, c, INF);
            }
        }
        if (((cov >> u) & 1u) && m[u] > 0) dinic.add_edge(u, t, m[u]);
    }
    return m_unc - dinic.max_flow(s, t);
}

int hd3_deficit(const Digraph &D, uint32_t Q) {
    int qsz = __builtin_popcount(Q);
    int s = D.n, t = D.n + 1;
    Dinic dinic(D.n + 2);
    uint32_t VmQ = ((1u << D.n) - 1) & ~Q;
    for (int v = 0; v < D.n; ++v) if ((VmQ >> v) & 1u) dinic.add_edge(v, t, 1);
    for (int q = 0; q < D.n; ++q) {
        if (!((Q >> q) & 1u)) continue;
        dinic.add_edge(s, q, 1);
        uint32_t d1 = D.und[q];
        uint32_t d2 = d1, x = d1;
        while (x) { int u = __builtin_ctz(x); x &= x - 1; d2 |= D.und[u]; }
        uint32_t d3 = d2; x = d2;
        while (x) { int u = __builtin_ctz(x); x &= x - 1; d3 |= D.und[u]; }
        uint32_t reach = d3 & VmQ;
        while (reach) { int v = __builtin_ctz(reach); reach &= reach - 1; dinic.add_edge(q, v, 1); }
    }
    return qsz - (int)dinic.max_flow(s, t);
}

int main() {
    mt19937_64 rng(314159265ULL);

    {
        int evals = 0, strict_nonokp = 0, min_pass = 1e9, ce = 0;
        for (int r = 0; r < 60; ++r) {
            int n = 7 + (r % 6);
            Digraph H(n);
            for (int i = 0; i < 7; ++i)
                for (int d : {1, 2, 4}) H.add_arc(i, (i + d) % 7);
            for (int u = 7; u < n; ++u)
                for (int v = 0; v < u; ++v)
                    if (rng() % 4 == 0) { if (rng() & 1) H.add_arc(u, v); else H.add_arc(v, u); }
            vector<long long> m(n, 10);
            for (int i = 0; i < n; ++i) m[i] = (rng() % 4 == 0) ? 0 : (1 + rng() % 500);
            vector<uint32_t> isets;
            enum_is(H, 0, (1u << n) - 1, isets, 4000);
            if ((int)isets.size() >= 4000) continue;
            auto eval = [&](const Digraph &G, const vector<long long> &w, const vector<uint32_t> &is) {
                uint32_t supp = 0; for (int i = 0; i < G.n; ++i) if (w[i] > 0) supp |= (1u << i);
                int pass = 0, dom1 = 0;
                for (uint32_t S : is) {
                    if ((supp & ~G.closed_out(S)) == 0) dom1++;
                    if (wh_def(G, w, S) == 0) pass++;
                }
                return pair<int,int>{pass, dom1};
            };
            auto [cp, cd] = eval(H, m, isets);
            for (int st = 0; st < 200; ++st) {
                Digraph H2 = H; vector<long long> m2 = m;
                bool gmove = (rng() % 3 == 0);
                if (gmove) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v) continue;
                    int op = rng() % 3;
                    if (op == 0) { H2.set_arc(u, v, true); H2.set_arc(v, u, false); }
                    else if (op == 1) { H2.set_arc(u, v, false); H2.set_arc(v, u, false); }
                    else { H2.set_arc(u, v, true); H2.set_arc(v, u, true); }
                } else {
                    int u = rng() % n;
                    m2[u] = (rng() % 4 == 0) ? 0 : (1 + rng() % 1000);
                }
                bool anypos = false; for (auto x : m2) if (x > 0) anypos = true;
                if (!anypos) continue;
                vector<uint32_t> is2;
                if (gmove) {
                    enum_is(H2, 0, (1u << n) - 1, is2, 4000);
                    if ((int)is2.size() >= 4000) continue;
                } else is2 = isets;
                auto [np, nd] = eval(H2, m2, is2);
                evals++;
                if (np == 0) { ce++; cout << "!!! WEIGHTED-HALL-IS CE at n=" << n << " !!!\n"; return 0; }
                if (nd == 0) { strict_nonokp++; min_pass = min(min_pass, np); }
                if (nd * 1000 + np <= cd * 1000 + cp || (rng() % 20 == 0)) {
                    H = move(H2); m = move(m2); isets = move(is2); cp = np; cd = nd;
                }
            }
        }
        cout << "[Weighted-Hall-IS SA (chi>=5 seeded)] evals=" << evals
             << " strict_nonOKP=" << strict_nonokp << " min_pass(dom1=0)=" << min_pass
             << " CEs=" << ce << "\n" << flush;
    }

    {
        int evals = 0, any_fails = 0, allmin_fails = 0, wh_fails = 0, wh_nonokp = 0;
        for (int r = 0; r < 40; ++r) {
            int n = 9 + (r % 6);
            Digraph D(n);
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if ((u % 3 + 1) % 3 == v % 3) D.add_arc(u, v);
            assert(D.is_strictly_unblocked());
            auto eval_d = [&](const Digraph &G) -> tuple<int,int,int> {
                if (!G.is_strictly_unblocked()) return {-1, 0, 0};
                auto qks = get_all_qks(G, 6000);
                if (qks.empty() || (int)qks.size() >= 6000) return {-1, 0, 0};
                int min_sz = 100;
                for (uint32_t Q : qks) min_sz = min(min_sz, __builtin_popcount(Q));
                int min_def_all = 100, max_def_min = 0, pass_cnt = 0;
                for (uint32_t Q : qks) {
                    int d = hd3_deficit(G, Q);
                    if (d == 0) pass_cnt++;
                    min_def_all = min(min_def_all, d);
                    if (__builtin_popcount(Q) == min_sz) max_def_min = max(max_def_min, d);
                }
                return {min_def_all, max_def_min, pass_cnt};
            };
            auto [c_any, c_min, c_pass] = eval_d(D);
            if (c_any < 0) continue;
            for (int st = 0; st < 150; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
                else if (op == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
                else { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
                auto [n_any, n_min, n_pass] = eval_d(D2);
                if (n_any < 0) continue;
                evals++;
                if (n_any > 0) any_fails++;
                if (n_min > 0) allmin_fails++;
                if (n_any > c_any || (n_any == c_any && n_min > c_min) ||
                    (n_any == c_any && n_min == c_min && n_pass <= c_pass) || (rng() % 15 == 0)) {
                    D = move(D2); c_any = n_any; c_min = n_min; c_pass = n_pass;
                }
            }
            auto qks = get_all_qks(D, 6000);
            if (!qks.empty() && (int)qks.size() < 6000) {
                for (int w = 0; w < 20; ++w) {
                    vector<long long> m(n);
                    for (int i = 0; i < n; ++i) m[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 500);
                    uint32_t supp = 0; for (int i = 0; i < n; ++i) if (m[i] > 0) supp |= (1u << i);
                    if (!supp) continue;
                    int pass = 0, dom1 = 0;
                    for (uint32_t Q : qks) {
                        if ((supp & ~D.closed_out(Q)) == 0) dom1++;
                        if (wh_def(D, m, Q) == 0) pass++;
                    }
                    if (pass == 0) wh_fails++;
                    if (dom1 == 0) wh_nonokp++;
                }
            }
        }
        cout << "[Strictly Unblocked SA] hd3_evals=" << evals
             << " Hd3_any_fails=" << any_fails << " Hd3_allmin_fails=" << allmin_fails
             << " | WH_nonOKP=" << wh_nonokp << " WH_fails=" << wh_fails << "\n" << flush;
    }

    return 0;
}
