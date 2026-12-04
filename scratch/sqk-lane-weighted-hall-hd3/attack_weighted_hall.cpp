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
                level[e.to] = level[u] + 1;
                q.push(e.to);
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
            e.cap -= tr;
            G[e.to][e.rev].cap += tr;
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
        out[u] |= (1u << v);
        in[v] |= (1u << u);
        und[u] |= (1u << v);
        und[v] |= (1u << u);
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
        while (x) {
            int u = __builtin_ctz(x);
            res |= out[u];
            x &= x - 1;
        }
        return res;
    }
    uint32_t dist2_out(uint32_t S) const {
        return closed_out(closed_out(S));
    }
};

void enum_qks_rec(const Digraph &H, uint32_t cur, uint32_t avail, uint32_t covered2,
                  vector<uint32_t> &qks, int cap) {
    if ((int)qks.size() >= cap) return;
    uint32_t all = (1u << H.n) - 1;
    if (covered2 == all) {
        qks.push_back(cur);
    }
    uint32_t rem_uncov = all & ~covered2;
    if (rem_uncov) {
        if ((covered2 | H.dist2_out(avail)) != all) return;
        int best_cnt = 100;
        uint32_t best_mask = 0;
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

vector<uint32_t> get_all_qks(const Digraph &H, int cap = 50000) {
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
        if (((cov >> u) & 1u) && m[u] > 0) {
            dinic.add_edge(u, t, m[u]);
        }
    }
    return m_unc - dinic.max_flow(s, t);
}

struct EvalResult {
    int total_qks = 0;
    int pass_cnt = 0;
    int dom1_cnt = 0;
    long long min_def = (1LL << 60);
    long long sum_def = 0;
};

EvalResult eval_weighted_hall(const Digraph &H, const vector<long long> &m, const vector<uint32_t> &qks) {
    EvalResult res;
    res.total_qks = (int)qks.size();
    uint32_t supp = 0;
    for (int i = 0; i < H.n; ++i) if (m[i] > 0) supp |= (1u << i);
    for (uint32_t Q : qks) {
        uint32_t cov = H.closed_out(Q);
        if ((supp & ~cov) == 0) res.dom1_cnt++;
        long long d = weighted_hall_deficit(H, m, Q);
        if (d == 0) res.pass_cnt++;
        if (d < res.min_def) res.min_def = d;
        res.sum_def += d;
    }
    return res;
}

vector<pair<int,int>> petersen_edges() {
    vector<pair<int,int>> E;
    for (int i = 0; i < 5; ++i) {
        E.push_back({i, (i+1)%5});
        E.push_back({i, i+5});
        E.push_back({i+5, 5 + (i+2)%5});
    }
    return E;
}

vector<pair<int,int>> grotzsch_edges() {
    vector<pair<int,int>> E;
    for (int i = 0; i < 5; ++i) {
        E.push_back({i, (i+1)%5});
        E.push_back({i+5, (i+1)%5});
        E.push_back({i+5, (i+4)%5});
        E.push_back({10, i+5});
    }
    return E;
}

void print_ce(const string &tag, const Digraph &H, const vector<long long> &m, const EvalResult &res) {
    cout << "\n!!! COUNTEREXAMPLE FOUND [" << tag << "] !!!\n";
    cout << "n=" << H.n << " total_qks=" << res.total_qks
         << " pass_cnt=" << res.pass_cnt << " min_def=" << res.min_def << "\n";
    cout << "m = [";
    for (int i = 0; i < H.n; ++i) cout << m[i] << (i+1<H.n?",":"");
    cout << "]\narcs = [";
    bool first = true;
    for (int u = 0; u < H.n; ++u)
        for (int v = 0; v < H.n; ++v)
            if ((H.out[u] >> v) & 1u) {
                if (!first) cout << ",";
                cout << "(" << u << "," << v << ")";
                first = false;
            }
    cout << "]\n" << flush;
}

int main() {
    mt19937_64 rng(20261204ULL);

    auto test_fixed_base = [&](const string &name, int n, const vector<pair<int,int>> &edges, int num_ori, int sa_steps) {
        int non_okp_cnt = 0;
        int min_pass_nonokp = 1e9;
        int ce_cnt = 0;
        for (int t = 0; t < num_ori; ++t) {
            Digraph H(n);
            for (auto [u, v] : edges) {
                if (rng() & 1) H.add_arc(u, v);
                else H.add_arc(v, u);
            }
            auto qks = get_all_qks(H, 20000);
            if (qks.empty() || (int)qks.size() >= 20000) continue;
            bool has_ok = false;
            uint32_t all = (1u << n) - 1;
            for (uint32_t Q : qks) if (H.closed_out(Q) == all) { has_ok = true; break; }
            if (has_ok) continue;
            non_okp_cnt++;

            vector<long long> m(n, 1);
            for (int i = 0; i < n; ++i) m[i] = 1 + (rng() % 50);
            auto cur = eval_weighted_hall(H, m, qks);
            if (cur.pass_cnt == 0) { ce_cnt++; print_ce(name, H, m, cur); return; }
            min_pass_nonokp = min(min_pass_nonokp, cur.pass_cnt);

            for (int step = 0; step < sa_steps; ++step) {
                auto m2 = m;
                int idx = rng() % n;
                int mode = rng() % 5;
                if (mode == 0) m2[idx] = 0;
                else if (mode == 1) m2[idx] = 1 + (rng() % 10);
                else if (mode == 2) m2[idx] = 1 + (rng() % 200);
                else if (mode == 3) m2[idx] = max(0LL, m2[idx] + (long long)(rng() % 41) - 20);
                else m2[idx] = (rng() % 2) ? (m2[idx] * 2 + 1) : (m2[idx] / 2);
                if (m2[idx] > 100000) m2[idx] = 100000;

                uint32_t supp = 0;
                for (int i = 0; i < n; ++i) if (m2[i] > 0) supp |= (1u << i);
                if (!supp) continue;

                auto nxt = eval_weighted_hall(H, m2, qks);
                if (nxt.pass_cnt == 0) { ce_cnt++; print_ce(name, H, m2, nxt); return; }
                if (nxt.dom1_cnt > 0) continue;
                min_pass_nonokp = min(min_pass_nonokp, nxt.pass_cnt);

                bool accept = false;
                if (nxt.pass_cnt < cur.pass_cnt) accept = true;
                else if (nxt.pass_cnt == cur.pass_cnt && nxt.sum_def >= cur.sum_def) accept = true;
                else if (nxt.pass_cnt == cur.pass_cnt + 1 && (rng() % 20 == 0)) accept = true;
                if (accept) { m = m2; cur = nxt; }
            }
        }
        cout << "[" << name << "] tested_ori=" << num_ori << " non_okp=" << non_okp_cnt
             << " min_pass(strict_nonOKP)=" << min_pass_nonokp << " CEs=" << ce_cnt << "\n" << flush;
    };

    test_fixed_base("Petersen_10", 10, petersen_edges(), 400, 400);
    test_fixed_base("Grotzsch_11", 11, grotzsch_edges(), 400, 400);

    auto run_joint_sa = [&](const string &name, int n, int chi_limit, int restarts, int steps) {
        int total_nonokp = 0;
        int min_pass = 1e9;
        int ce_cnt = 0;
        int min_pass_all = 1e9;

        for (int r = 0; r < restarts; ++r) {
            vector<int> col(n);
            for (int i = 0; i < n; ++i) col[i] = (chi_limit > 0) ? (i % chi_limit) : i;

            Digraph H(n);
            if (r % 2 == 0) {
                H.add_arc(0,1); H.add_arc(1,2); H.add_arc(2,0);
            } else {
                for (int i = 0; i < 5; ++i) H.add_arc(i, (i+1)%5);
            }
            double p = 0.15 + 0.25 * ((r % 5) / 4.0);
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (chi_limit > 0 && col[u] == col[v]) continue;
                    if ((H.und[u] >> v) & 1u) continue;
                    if ((double)(rng() % 1000) / 1000.0 < p) {
                        if (rng() & 1) H.add_arc(u, v);
                        else H.add_arc(v, u);
                    }
                }
            }

            vector<long long> m(n, 1);
            for (int i = 0; i < n; ++i) m[i] = (rng() % 4 == 0) ? 0 : (1 + rng() % 100);
            m[0] = 10; m[1] = 10; m[2] = 10;

            auto qks = get_all_qks(H, 4000);
            if (qks.empty() || (int)qks.size() >= 4000) continue;
            auto cur = eval_weighted_hall(H, m, qks);
            if (cur.pass_cnt == 0) { ce_cnt++; print_ce(name, H, m, cur); return; }

            for (int st = 0; st < steps; ++st) {
                Digraph H2 = H;
                vector<long long> m2 = m;
                bool graph_move = (rng() % 3 == 0);
                if (graph_move) {
                    int u = rng() % n, v = rng() % n;
                    if (u == v || (chi_limit > 0 && col[u] == col[v])) continue;
                    int op = rng() % 3;
                    if (op == 0) { H2.set_arc(u, v, true); H2.set_arc(v, u, false); }
                    else if (op == 1) { H2.set_arc(u, v, false); H2.set_arc(v, u, false); }
                    else { H2.set_arc(u, v, true); H2.set_arc(v, u, true); }
                } else {
                    int u = rng() % n;
                    int op = rng() % 5;
                    if (op == 0) m2[u] = 0;
                    else if (op == 1) m2[u] = 1 + (rng() % 20);
                    else if (op == 2) m2[u] = 1 + (rng() % 500);
                    else if (op == 3) m2[u] = max(0LL, m2[u] + (long long)(rng() % 101) - 50);
                    else m2[u] = m2[u] * 3 + 1;
                    if (m2[u] > 100000) m2[u] = 100000;
                }
                uint32_t supp = 0;
                for (int i = 0; i < n; ++i) if (m2[i] > 0) supp |= (1u << i);
                if (!supp) continue;

                auto qks2 = graph_move ? get_all_qks(H2, 4000) : qks;
                if (qks2.empty() || (int)qks2.size() >= 4000) continue;
                auto nxt = eval_weighted_hall(H2, m2, qks2);
                if (nxt.pass_cnt == 0) { ce_cnt++; print_ce(name, H2, m2, nxt); return; }

                if (nxt.dom1_cnt == 0) {
                    total_nonokp++;
                    if (nxt.pass_cnt < min_pass) {
                        min_pass = nxt.pass_cnt;
                    }
                }
                min_pass_all = min(min_pass_all, nxt.pass_cnt);

                auto score = [&](const EvalResult &e) -> double {
                    return e.dom1_cnt * 1000.0 + e.pass_cnt * 10.0 - min(5.0, (double)e.sum_def / 10000.0);
                };
                double sc1 = score(cur), sc2 = score(nxt);
                if (sc2 <= sc1 || ((rng() % 100) < 5)) {
                    H = move(H2); m = move(m2); qks = move(qks2); cur = nxt;
                }
            }
        }
        cout << "[" << name << "] n=" << n << " chi<=" << chi_limit
             << " strict_nonOKP_evals=" << total_nonokp
             << " min_pass(dom1=0)=" << min_pass
             << " min_pass(all)=" << min_pass_all
             << " CEs=" << ce_cnt << "\n" << flush;
    };

    run_joint_sa("3Col_SA_n9", 9, 3, 60, 400);
    run_joint_sa("3Col_SA_n12", 12, 3, 60, 400);
    run_joint_sa("4Col_SA_n10", 10, 4, 60, 400);
    run_joint_sa("4Col_SA_n13", 13, 4, 60, 400);
    run_joint_sa("Gen_SA_n10", 10, 0, 60, 400);
    run_joint_sa("Gen_SA_n14", 14, 0, 50, 350);

    return 0;
}
