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

vector<uint32_t> get_all_qks(const Digraph &H, int cap = 15000) {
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

int main() {
    mt19937_64 rng(998244353ULL);

    auto attack_graph_weights = [&](const string &name, const Digraph &H, int restarts, int steps) {
        auto qks = get_all_qks(H, 15000);
        if (qks.empty() || (int)qks.size() >= 15000) return;
        int min_pass_nonokp = 1e9, nonokp_hits = 0, ce = 0;
        for (int r = 0; r < restarts; ++r) {
            vector<long long> m(H.n);
            for (int i = 0; i < H.n; ++i) m[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 200);
            auto eval = [&](const vector<long long> &w) {
                uint32_t supp = 0; for (int i = 0; i < H.n; ++i) if (w[i] > 0) supp |= (1u << i);
                int pass = 0, dom1 = 0; long long sdef = 0;
                for (uint32_t Q : qks) {
                    if ((supp & ~H.closed_out(Q)) == 0) dom1++;
                    long long d = weighted_hall_deficit(H, w, Q);
                    if (d == 0) pass++;
                    sdef += d;
                }
                return tuple<int,int,long long>{pass, dom1, sdef};
            };
            auto [cp, cd, cs] = eval(m);
            if (cp == 0) { ce++; cout << "CE on " << name << "!\n"; return; }
            for (int st = 0; st < steps; ++st) {
                auto m2 = m;
                int u = rng() % H.n;
                int op = rng() % 5;
                if (op == 0) m2[u] = 0;
                else if (op == 1) m2[u] = 1 + rng() % 10;
                else if (op == 2) m2[u] = 1 + rng() % 1000;
                else if (op == 3) m2[u] = max(0LL, m2[u] + (long long)(rng() % 101) - 50);
                else m2[u] = min(100000LL, m2[u] * 2 + 1);
                bool anypos = false; for (auto x : m2) if (x > 0) anypos = true;
                if (!anypos) continue;
                auto [np, nd, ns] = eval(m2);
                if (np == 0) {
                    ce++;
                    cout << "\n!!! WEIGHTED-HALL CE ON " << name << " !!!\nm=[";
                    for (int i = 0; i < H.n; ++i) cout << m2[i] << (i+1<H.n?",":"");
                    cout << "]\n" << flush;
                    return;
                }
                if (nd == 0) { nonokp_hits++; min_pass_nonokp = min(min_pass_nonokp, np); }
                double sc1 = cd * 1000.0 + cp * 10.0 - min(5.0, (double)cs / 10000.0);
                double sc2 = nd * 1000.0 + np * 10.0 - min(5.0, (double)ns / 10000.0);
                if (sc2 <= sc1 || (rng() % 20 == 0)) { m = m2; cp = np; cd = nd; cs = ns; }
            }
        }
        cout << "[" << name << "] n=" << H.n << " qks=" << qks.size()
             << " nonokp_hits=" << nonokp_hits << " min_pass(dom1=0)=" << min_pass_nonokp
             << " CEs=" << ce << "\n" << flush;
    };

    {
        Digraph P7(7);
        for (int i = 0; i < 7; ++i)
            for (int d : {1, 2, 4}) P7.add_arc(i, (i + d) % 7);
        attack_graph_weights("Paley7", P7, 20, 400);

        Digraph P7ext(14);
        for (int i = 0; i < 7; ++i) {
            for (int d : {1, 2, 4}) P7ext.add_arc(i, (i + d) % 7);
            P7ext.add_arc(i, i + 7);
            P7ext.add_arc(i + 7, (i + 3) % 7);
        }
        attack_graph_weights("Paley7_ext14_a", P7ext, 20, 400);

        Digraph P7ext2(14);
        for (int i = 0; i < 7; ++i) {
            for (int d : {1, 2, 4}) P7ext2.add_arc(i, (i + d) % 7);
            P7ext2.add_arc(i, i + 7);
            P7ext2.add_arc(i + 7, 7 + (i + 1) % 7);
        }
        attack_graph_weights("Paley7_ext14_cyc", P7ext2, 20, 400);
    }

    {
        vector<pair<int,int>> E;
        for (int u = 0; u < 4; ++u)
            for (int v = u + 1; v < 4; ++v) E.push_back({u, v});
        for (int u = 0; u < 4; ++u) {
            for (int v = 0; v < 4; ++v) if (u != v) E.push_back({u + 4, v});
            E.push_back({8, u + 4});
        }
        int nonokp_ori = 0, min_pass = 1e9, ce = 0;
        for (int t = 0; t < 200; ++t) {
            Digraph H(9);
            for (auto [u, v] : E) if (rng() & 1) H.add_arc(u, v); else H.add_arc(v, u);
            auto qks = get_all_qks(H, 5000);
            bool has_ok = false; uint32_t all = (1u << 9) - 1;
            for (uint32_t Q : qks) if (H.closed_out(Q) == all) { has_ok = true; break; }
            if (has_ok) continue;
            nonokp_ori++;
            vector<long long> m(9);
            for (int r = 0; r < 10; ++r) {
                for (int i = 0; i < 9; ++i) m[i] = (rng() % 3 == 0) ? 0 : (1 + rng() % 300);
                uint32_t supp = 0; for (int i = 0; i < 9; ++i) if (m[i] > 0) supp |= (1u << i);
                if (!supp) continue;
                int pass = 0, dom1 = 0;
                for (uint32_t Q : qks) {
                    if ((supp & ~H.closed_out(Q)) == 0) dom1++;
                    if (weighted_hall_deficit(H, m, Q) == 0) pass++;
                }
                if (pass == 0) { ce++; cout << "CE on Mycielski(K4)!\n"; break; }
                if (dom1 == 0) min_pass = min(min_pass, pass);
            }
        }
        cout << "[Mycielski(K4)_chi5] nonokp_ori=" << nonokp_ori
             << " min_pass(dom1=0)=" << min_pass << " CEs=" << ce << "\n" << flush;
    }

    {
        int evals = 0, any_fails = 0, allmin_fails = 0, max_min_def = 0;
        Digraph best_allmin_ce; uint32_t best_Q = 0; int best_def = 0;
        for (int r = 0; r < 40; ++r) {
            int n = 12 + (r % 5);
            vector<int> col(n);
            for (int i = 0; i < n; ++i) col[i] = i % 4;
            Digraph D(n);
            for (int i = 0; i < n; ++i) {
                int j = (i + 1) % n;
                if (col[i] != col[j]) D.add_arc(i, j);
            }
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v) {
                    if (col[u] == col[v]) continue;
                    if (rng() % 10 == 0) { if (rng() & 1) D.add_arc(u, v); else D.add_arc(v, u); }
                }
            auto score_hd3 = [&](const Digraph &G) -> tuple<int,int,int,uint32_t> {
                if (!G.is_source_free()) return {-1, 0, 0, 0};
                auto qks = get_all_qks(G, 6000);
                if (qks.empty() || (int)qks.size() >= 6000) return {-1, 0, 0, 0};
                int min_sz = 100;
                for (uint32_t Q : qks) min_sz = min(min_sz, __builtin_popcount(Q));
                int min_def_all = 100, max_def_min = 0, pass_cnt = 0;
                uint32_t worst_minQ = 0;
                for (uint32_t Q : qks) {
                    int d = hd3_deficit(G, Q);
                    if (d == 0) pass_cnt++;
                    min_def_all = min(min_def_all, d);
                    if (__builtin_popcount(Q) == min_sz && d > max_def_min) {
                        max_def_min = d; worst_minQ = Q;
                    }
                }
                return {min_def_all, max_def_min, pass_cnt, worst_minQ};
            };
            auto [c_any, c_min, c_pass, c_q] = score_hd3(D);
            if (c_any < 0) continue;
            for (int st = 0; st < 250; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v || col[u] == col[v]) continue;
                int op = rng() % 3;
                if (op == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
                else if (op == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
                else { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
                auto [n_any, n_min, n_pass, n_q] = score_hd3(D2);
                if (n_any < 0) continue;
                evals++;
                if (n_any > 0) { any_fails++; cout << "2-KP Hd3_any CE at n=" << n << "!\n"; }
                if (n_min > 0) {
                    allmin_fails++;
                    if (n_min > best_def) { best_def = n_min; best_allmin_ce = D2; best_Q = n_q; }
                }
                max_min_def = max(max_min_def, n_min);
                if (n_any > c_any || (n_any == c_any && n_min > c_min) ||
                    (n_any == c_any && n_min == c_min && n_pass <= c_pass) || (rng() % 20 == 0)) {
                    D = move(D2); c_any = n_any; c_min = n_min; c_pass = n_pass; c_q = n_q;
                }
            }
        }
        cout << "[2-KP SA Hd3] evals=" << evals << " Hd3_any_fails=" << any_fails
             << " Hd3_allmin_fails=" << allmin_fails << " max_min_def=" << max_min_def << "\n" << flush;
        if (best_def > 0) {
            cout << "  2-KP Hd3_allmin CE found! n=" << best_allmin_ce.n << " def=" << best_def << " Q_mask=" << best_Q << "\n";
        }
    }

    {
        int evals = 0, any_fails = 0, allmin_fails = 0;
        for (int r = 0; r < 30; ++r) {
            int n = 9 + (r % 6);
            Digraph D(n);
            for (int i = 0; i + 2 < n; i += 2) {
                D.add_arc(i, i+1); D.add_arc(i+1, i+2); D.add_arc(i+2, i);
            }
            if (n % 2 == 0) {
                D.add_arc(n-2, n-1); D.add_arc(n-1, n-3); D.add_arc(n-3, n-2);
            }
            if (!is_local_in_king_covered(D)) continue;
            auto eval = [&](const Digraph &G) -> tuple<int,int,int> {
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
            auto [c_any, c_min, c_pass] = eval(D);
            if (c_any < 0) continue;
            for (int st = 0; st < 200; ++st) {
                Digraph D2 = D;
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                int op = rng() % 3;
                if (op == 0) { D2.set_arc(u, v, true); D2.set_arc(v, u, false); }
                else if (op == 1) { D2.set_arc(u, v, false); D2.set_arc(v, u, false); }
                else { D2.set_arc(u, v, false); D2.set_arc(v, u, true); }
                auto [n_any, n_min, n_pass] = eval(D2);
                if (n_any < 0) continue;
                evals++;
                if (n_any > 0) any_fails++;
                if (n_min > 0) allmin_fails++;
                if (n_any > c_any || (n_any == c_any && n_min > c_min) ||
                    (n_any == c_any && n_min == c_min && n_pass <= c_pass) || (rng() % 20 == 0)) {
                    D = move(D2); c_any = n_any; c_min = n_min; c_pass = n_pass;
                }
            }
        }
        cout << "[Unblocked/LIK SA Hd3] evals=" << evals << " Hd3_any_fails=" << any_fails
             << " Hd3_allmin_fails=" << allmin_fails << "\n" << flush;
    }

    return 0;
}
