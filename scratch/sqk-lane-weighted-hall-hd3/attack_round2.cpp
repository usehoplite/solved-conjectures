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
    bool is_source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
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

vector<uint32_t> get_all_qks(const Digraph &H, int cap = 10000) {
    vector<uint32_t> qks;
    enum_qks_rec(H, 0, (1u << H.n) - 1, 0, qks, cap);
    return qks;
}

long long weighted_hall_deficit(const Digraph &H, const vector<long long> &m, uint32_t Q) {
    uint32_t cov = H.closed_out(Q);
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

bool is_local_in_king_covered(const Digraph &D) {
    for (int v = 0; v < D.n; ++v) {
        uint32_t inv = D.in[v];
        if (!inv) return false;
        bool ok = false;
        uint32_t x = inv;
        while (x) {
            int u = __builtin_ctz(x); x &= x - 1;
            if ((inv & ~D.dist2_out(1u << u)) == 0) { ok = true; break; }
        }
        if (!ok) return false;
    }
    return true;
}

Digraph seed_lik_high_diam(int n, mt19937_64 &rng) {
    Digraph D(n);
    int core = (n >= 10 && (rng() & 1)) ? 7 : 3;
    if (core == 7) {
        for (int i = 0; i < 7; ++i)
            for (int d : {1, 2, 4}) D.add_arc(i, (i + d) % 7);
    } else {
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
    }
    for (int v = core; v < n; ++v) {
        int p = (rng() % 3 == 0) ? (v - 1) : (rng() % v);
        D.add_arc(p, v);
    }
    return D;
}

int main() {
    mt19937_64 rng(123456789ULL);

    {
        int tested = 0, nonokp = 0, min_pass = 1e9, ce = 0;
        for (int r = 0; r < 60; ++r) {
            int n1 = (r % 2 == 0) ? 7 : 5;
            int n2 = 4 + (r % 4);
            int n = n1 + n2;
            Digraph H(n);
            if (n1 == 7) {
                for (int i = 0; i < 7; ++i) for (int d : {1,2,4}) H.add_arc(i, (i+d)%7);
            } else {
                for (int i = 0; i < 5; ++i) { H.add_arc(i, (i+1)%5); H.add_arc(i, (i+2)%5); }
            }
            for (int u = 0; u < n1; ++u)
                for (int v = n1; v < n; ++v) {
                    int op = rng() % 3;
                    if (op == 0) H.add_arc(u, v);
                    else if (op == 1) H.add_arc(v, u);
                    else { H.add_arc(u, v); H.add_arc(v, u); }
                }
            auto qks = get_all_qks(H, 5000);
            if (qks.empty() || (int)qks.size() >= 5000) continue;
            vector<long long> m(n);
            for (int i = 0; i < n; ++i) m[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 200);
            for (int st = 0; st < 200; ++st) {
                auto m2 = m;
                int u = rng() % n;
                int op = rng() % 4;
                if (op == 0) m2[u] = 0;
                else if (op == 1) m2[u] = 1 + rng() % 20;
                else if (op == 2) m2[u] = 1 + rng() % 1000;
                else m2[u] = min(100000LL, m2[u] * 2 + 1);
                uint32_t supp = 0; for (int i = 0; i < n; ++i) if (m2[i] > 0) supp |= (1u << i);
                if (!supp) continue;
                int pass = 0, dom1 = 0;
                for (uint32_t Q : qks) {
                    if ((supp & ~H.closed_out(Q)) == 0) dom1++;
                    if (weighted_hall_deficit(H, m2, Q) == 0) pass++;
                }
                tested++;
                if (pass == 0) { ce++; cout << "COGRAPH WH-WLQK CE!\n"; break; }
                if (dom1 == 0) { nonokp++; min_pass = min(min_pass, pass); }
                if (dom1 == 0 && (pass <= min_pass + 2 || rng() % 10 == 0)) m = m2;
            }
        }
        cout << "[Cograph Join K_a bowtie E_b WH-WLQK] evals=" << tested
             << " strict_nonOKP=" << nonokp << " min_pass(dom1=0)=" << min_pass
             << " CEs=" << ce << "\n" << flush;
    }

    {
        int hd3_evals = 0, hd3_any_fails = 0, hd3_allmin_fails = 0;
        int wh_evals = 0, wh_nonokp = 0, wh_min_pass = 1e9, wh_fails = 0;
        for (int r = 0; r < 50; ++r) {
            int n = 10 + (r % 6);
            Digraph D = seed_lik_high_diam(n, rng);
            assert(is_local_in_king_covered(D));
            auto eval_hd3 = [&](const Digraph &G) -> tuple<int,int,int> {
                if (!is_local_in_king_covered(G)) return {-1, 0, 0};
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
            auto [c_any, c_min, c_pass] = eval_hd3(D);
            if (c_any < 0) continue;
            for (int st = 0; st < 150; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
                else if (op == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
                else { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
                auto [n_any, n_min, n_pass] = eval_hd3(D2);
                if (n_any < 0) continue;
                hd3_evals++;
                if (n_any > 0) { hd3_any_fails++; cout << "LIK Hd3_any CE at n=" << n << "!\n"; }
                if (n_min > 0) { hd3_allmin_fails++; cout << "LIK Hd3_allmin CE at n=" << n << "!\n"; }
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
                        if (weighted_hall_deficit(D, m, Q) == 0) pass++;
                    }
                    wh_evals++;
                    if (pass == 0) { wh_fails++; cout << "LIK WH-WLQK CE!\n"; }
                    if (dom1 == 0) { wh_nonokp++; wh_min_pass = min(wh_min_pass, pass); }
                }
            }
        }
        cout << "[High-Diam LIK SA] hd3_evals=" << hd3_evals
             << " Hd3_any_fails=" << hd3_any_fails
             << " Hd3_allmin_fails=" << hd3_allmin_fails
             << " | WH_evals=" << wh_evals << " WH_nonOKP=" << wh_nonokp
             << " WH_min_pass=" << wh_min_pass << " WH_fails=" << wh_fails << "\n" << flush;
    }

    {
        int evals = 0, nonokp = 0, min_pass = 1e9, ce = 0;
        for (int r = 0; r < 30; ++r) {
            int n = 15;
            Digraph H(n);
            for (int i = 0; i < 7; ++i)
                for (int d : {1, 2, 4}) {
                    H.add_arc(i, (i + d) % 7);
                    H.add_arc(8 + i, 8 + (i + d) % 7);
                }
            for (int i = 0; i < 7; ++i) {
                if (rng() % 3 == 0) { if (rng() & 1) H.add_arc(i, 7); else H.add_arc(7, i); }
                if (rng() % 3 == 0) { if (rng() & 1) H.add_arc(8 + i, 7); else H.add_arc(7, 8 + i); }
            }
            auto qks = get_all_qks(H, 5000);
            if (qks.empty() || (int)qks.size() >= 5000) continue;
            vector<long long> m(n, 1);
            for (int i = 0; i < n; ++i) m[i] = (i == 7) ? 0 : (1 + rng() % 500);
            for (int st = 0; st < 200; ++st) {
                auto m2 = m;
                int u = rng() % n;
                m2[u] = (rng() % 4 == 0) ? 0 : (1 + rng() % 1000);
                uint32_t supp = 0; for (int i = 0; i < n; ++i) if (m2[i] > 0) supp |= (1u << i);
                if (!supp) continue;
                int pass = 0, dom1 = 0;
                for (uint32_t Q : qks) {
                    if ((supp & ~H.closed_out(Q)) == 0) dom1++;
                    if (weighted_hall_deficit(H, m2, Q) == 0) pass++;
                }
                evals++;
                if (pass == 0) { ce++; cout << "P7-bridge-P7 WH-WLQK CE!\n"; break; }
                if (dom1 == 0) { nonokp++; min_pass = min(min_pass, pass); }
                if (dom1 == 0 && (pass <= min_pass + 3 || rng() % 10 == 0)) m = m2;
            }
        }
        cout << "[P7-bridge-P7 (n=15, chi=7)] evals=" << evals
             << " strict_nonOKP=" << nonokp << " min_pass(dom1=0)=" << min_pass
             << " CEs=" << ce << "\n" << flush;
    }

    return 0;
}
