#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

struct Digraph {
    int n;
    vector<vector<int>> out, in;
    Digraph(int n = 0) : n(n), out(n), in(n) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        for (int x : out[u]) if (x == v) return;
        out[u].push_back(v);
        in[v].push_back(u);
    }
};

struct UppStats {
    int d_out, S_sz, T_sz, S_rep_sz, a1, upp, uplus;
};

UppStats eval_upp_vertex(const Digraph& D, int v) {
    int n = D.n;
    vector<uint8_t> in_Npv(n, 0);
    in_Npv[v] = 1;
    for (int x : D.out[v]) in_Npv[x] = 1;

    vector<int> S;
    vector<uint8_t> in_S(n, 0);
    for (int w = 0; w < n; ++w) {
        if (in_Npv[w]) continue;
        bool ok = !D.in[w].empty();
        for (int u : D.in[w]) if (!in_Npv[u]) { ok = false; break; }
        if (ok) { S.push_back(w); in_S[w] = 1; }
    }

    vector<uint8_t> in_U(n, 0);
    for (int w = 0; w < n; ++w) if (in_Npv[w] || in_S[w]) in_U[w] = 1;

    vector<int> T;
    vector<uint8_t> in_T(n, 0);
    for (int s : S) {
        for (int w : D.out[s]) {
            if (!in_U[w] && !in_T[w]) { in_T[w] = 1; T.push_back(w); }
        }
    }

    int a1 = 1;
    for (int u : D.in[v]) if (in_S[u]) { a1 = 0; break; }

    int d_out = (int)D.out[v].size();
    int S_sz = (int)S.size();
    int T_sz = (int)T.size();
    int uplus = 1 + d_out + T_sz - S_sz;

    vector<int> Npv_list;
    if (a1 == 0) {
        Npv_list.push_back(v);
        for (int x : D.out[v]) Npv_list.push_back(x);
    }

    int num_req = T_sz + S_sz + (int)Npv_list.size();
    vector<vector<int>> cover(S_sz);
    for (int i = 0; i < S_sz; ++i) {
        int s = S[i];
        vector<uint8_t> r1(n, 0), r2(n, 0);
        r1[s] = 1;
        for (int x : D.out[s]) r1[x] = 1;
        r2 = r1;
        for (int x : D.out[s]) for (int y : D.out[x]) r2[y] = 1;
        for (int j = 0; j < T_sz; ++j) if (r1[T[j]]) cover[i].push_back(j);
        for (int j = 0; j < S_sz; ++j) if (r2[S[j]]) cover[i].push_back(T_sz + j);
        for (int j = 0; j < (int)Npv_list.size(); ++j) if (r2[Npv_list[j]]) cover[i].push_back(T_sz + S_sz + j);
    }

    vector<vector<int>> req_by(num_req);
    for (int i = 0; i < S_sz; ++i) for (int r : cover[i]) req_by[r].push_back(i);
    for (int r = 0; r < num_req; ++r) {
        if (req_by[r].empty()) return {d_out, S_sz, T_sz, S_sz + 100, a1, -999, uplus};
    }

    int best = S_sz;
    vector<uint8_t> cov(num_req, 0), used(S_sz, 0);
    int forced_cnt = 0;
    for (int r = 0; r < num_req; ++r) {
        if (req_by[r].size() == 1) {
            int i = req_by[r][0];
            if (!used[i]) {
                used[i] = 1;
                forced_cnt++;
                for (int rr : cover[i]) cov[rr] = 1;
            }
        }
    }

    auto dfs = [&](auto& self, int cur_cnt) -> void {
        if (cur_cnt >= best) return;
        int pick_r = -1, min_deg = 1e9;
        for (int r = 0; r < num_req; ++r) {
            if (!cov[r]) {
                int deg = (int)req_by[r].size();
                if (deg < min_deg) { min_deg = deg; pick_r = r; }
            }
        }
        if (pick_r == -1) { best = cur_cnt; return; }
        for (int i : req_by[pick_r]) {
            if (used[i]) continue;
            used[i] = 1;
            vector<int> newly;
            for (int rr : cover[i]) if (!cov[rr]) { cov[rr] = 1; newly.push_back(rr); }
            self(self, cur_cnt + 1);
            for (int rr : newly) cov[rr] = 0;
            used[i] = 0;
        }
    };
    dfs(dfs, forced_cnt);

    int upp = 1 + d_out + S_sz + T_sz - 2 * best;
    return {d_out, S_sz, T_sz, best, a1, upp, uplus};
}

struct EvalRes {
    int max_upp;
    int nonneg;
    int sum_pos;
};

EvalRes eval_digraph(const Digraph& D) {
    int mx = -1000000, nn = 0, sp = 0;
    for (int v = 0; v < D.n; ++v) {
        auto st = eval_upp_vertex(D, v);
        mx = max(mx, st.upp);
        if (st.upp >= 0) { nn++; sp += (st.upp + 1); }
    }
    return {mx, nn, sp};
}

Digraph build_parity2() {
    int m = 12, q = 3;
    Digraph D(m * (1 + q));
    vector<int> gen = {1, 3, 7};
    for (int h = 0; h < m; ++h) {
        for (int g : gen) D.add_arc(h, (h + g) % m);
        for (int j = 0; j < q; ++j) {
            int p = m + h * q + j;
            D.add_arc(h, p);
            if (h % 2 == 0) {
                D.add_arc(p, 1);
                D.add_arc(p, 3);
            } else {
                D.add_arc(p, 0);
                D.add_arc(p, 2);
            }
        }
    }
    return D;
}

int main() {
    auto Dp2 = build_parity2();
    auto rp2 = eval_digraph(Dp2);
    cout << "=== Parity-2 Cay(Z_12,{1,3,7})+3p (n=48) ===\n";
    cout << "  max_U++=" << rp2.max_upp << " nonneg=" << rp2.nonneg << "/48\n";
    for (int h = 0; h < 12; ++h) {
        auto st = eval_upp_vertex(Dp2, h);
        cout << "  hub " << h << ": d+=" << st.d_out << " |S|=" << st.S_sz
             << " |T|=" << st.T_sz << " |Srep|=" << st.S_rep_sz
             << " a1=" << st.a1 << " U++=" << st.upp << "\n";
    }

    cout << "\n=== Testing K_{3,3}^<-> + 3p(parity-2) (n=24, digons) ===\n";
    {
        int m = 6, q = 3;
        Digraph D(m * (1 + q));
        for (int a : {0, 2, 4}) for (int b : {1, 3, 5}) { D.add_arc(a, b); D.add_arc(b, a); }
        for (int h = 0; h < m; ++h) {
            for (int j = 0; j < q; ++j) {
                int p = m + h * q + j;
                D.add_arc(h, p);
                if (h % 2 == 0) { D.add_arc(p, 1); D.add_arc(p, 3); }
                else { D.add_arc(p, 0); D.add_arc(p, 2); }
            }
        }
        auto r = eval_digraph(D);
        cout << "  K_{3,3}^<-> + 3p(parity-2) (n=24, digons): max_U++=" << r.max_upp
             << " nonneg=" << r.nonneg << "/24\n";
        for (int h = 0; h < m; ++h) {
            auto st = eval_upp_vertex(D, h);
            cout << "    hub " << h << ": |S|=" << st.S_sz << " |T|=" << st.T_sz
                 << " |Srep|=" << st.S_rep_sz << " U++=" << st.upp << "\n";
        }
    }

    cout << "\n=== Deep SA on K_{3,3}^<-> + 3p(parity-2) (n=24, ONLY 2/24 hubs at 0!) and extensions ===\n";
    mt19937 rng(2026);

    auto run_sa = [&](const string& name, Digraph D, int steps) {
        int n = D.n;
        vector<vector<uint8_t>> adj(n, vector<uint8_t>(n, 0));
        vector<int> dout(n, 0), din(n, 0);
        for (int u = 0; u < n; ++u)
            for (int v : D.out[u]) { adj[u][v] = 1; dout[u]++; din[v]++; }

        auto to_D = [&]() {
            Digraph G(n);
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if (adj[u][v]) G.add_arc(u, v);
            return G;
        };

        auto cur = eval_digraph(D);
        auto best = cur;
        for (int st = 0; st < steps; ++st) {
            int op = rng() % 3;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (op == 0) {
                if (adj[u][v]) {
                    if (dout[u] <= 1 || din[v] <= 1) continue;
                    adj[u][v] = 0; dout[u]--; din[v]--;
                    auto ne = eval_digraph(to_D());
                    if (ne.max_upp < cur.max_upp ||
                        (ne.max_upp == cur.max_upp && ne.nonneg < cur.nonneg) ||
                        (ne.max_upp == cur.max_upp && ne.nonneg == cur.nonneg && ne.sum_pos <= cur.sum_pos)) {
                        cur = ne;
                        if (ne.max_upp < best.max_upp || (ne.max_upp == best.max_upp && ne.nonneg < best.nonneg)) best = ne;
                    } else {
                        adj[u][v] = 1; dout[u]++; din[v]++;
                    }
                } else {
                    if (dout[u] >= 6) continue;
                    adj[u][v] = 1; dout[u]++; din[v]++;
                    auto ne = eval_digraph(to_D());
                    if (ne.max_upp < cur.max_upp ||
                        (ne.max_upp == cur.max_upp && ne.nonneg < cur.nonneg) ||
                        (ne.max_upp == cur.max_upp && ne.nonneg == cur.nonneg && ne.sum_pos <= cur.sum_pos)) {
                        cur = ne;
                        if (ne.max_upp < best.max_upp || (ne.max_upp == best.max_upp && ne.nonneg < best.nonneg)) best = ne;
                    } else {
                        adj[u][v] = 0; dout[u]--; din[v]--;
                    }
                }
            } else {
                if (dout[u] == 0) continue;
                vector<int> outs;
                for (int x = 0; x < n; ++x) if (adj[u][x]) outs.push_back(x);
                int v1 = outs[rng() % outs.size()];
                int v2 = rng() % n;
                if (v2 == u || v2 == v1 || adj[u][v2] || din[v1] <= 1) continue;
                adj[u][v1] = 0; din[v1]--;
                adj[u][v2] = 1; din[v2]++;
                auto ne = eval_digraph(to_D());
                if (ne.max_upp < cur.max_upp ||
                    (ne.max_upp == cur.max_upp && ne.nonneg < cur.nonneg) ||
                    (ne.max_upp == cur.max_upp && ne.nonneg == cur.nonneg && ne.sum_pos <= cur.sum_pos)) {
                    cur = ne;
                    if (ne.max_upp < best.max_upp || (ne.max_upp == best.max_upp && ne.nonneg < best.nonneg)) best = ne;
                } else {
                    adj[u][v2] = 0; din[v2]--;
                    adj[u][v1] = 1; din[v1]++;
                }
            }
            if (best.max_upp < 0) {
                cout << "!!! COUNTEREXAMPLE FOUND in " << name << " at step " << st
                     << ": max_U++=" << best.max_upp << " !!!\n";
                for (int a = 0; a < n; ++a) {
                    cout << "  " << a << " ->";
                    for (int b = 0; b < n; ++b) if (adj[a][b]) cout << " " << b;
                    cout << "\n";
                }
                return true;
            }
        }
        cout << "  SA[" << name << "] (" << steps << " steps): best max_U++=" << best.max_upp
             << " nonneg=" << best.nonneg << "/" << n << "\n";
        return false;
    };

    {
        int m = 6, q = 3;
        Digraph D(m * (1 + q));
        for (int a : {0, 2, 4}) for (int b : {1, 3, 5}) { D.add_arc(a, b); D.add_arc(b, a); }
        for (int h = 0; h < m; ++h) {
            for (int j = 0; j < q; ++j) {
                int p = m + h * q + j;
                D.add_arc(h, p);
                if (h % 2 == 0) { D.add_arc(p, 1); D.add_arc(p, 3); }
                else { D.add_arc(p, 0); D.add_arc(p, 2); }
            }
        }
        if (run_sa("K33_p2_n24", D, 15000)) return 0;
    }

    {
        Digraph D(6 + 4 * 3 + 2 * 4);
        for (int a : {0, 2}) for (int b : {1, 3, 5}) D.add_arc(a, b);
        for (int b : {1, 3}) for (int a : {0, 2, 4}) D.add_arc(b, a);
        for (int b : {1, 3}) D.add_arc(4, b);
        for (int a : {0, 2}) D.add_arc(5, a);
        int idx = 6;
        for (int h = 0; h < 6; ++h) {
            int q = (h < 4 ? 3 : 4);
            for (int j = 0; j < q; ++j) {
                int p = idx++;
                D.add_arc(h, p);
                if (h % 2 == 0) { D.add_arc(p, 1); D.add_arc(p, 3); }
                else { D.add_arc(p, 0); D.add_arc(p, 2); }
            }
        }
        auto r = eval_digraph(D);
        cout << "  Mixed K33 (0..3:3p, 4..5:4p, n=26): max_U++=" << r.max_upp
             << " nonneg=" << r.nonneg << "/26\n";
        if (run_sa("Mixed_K33_n26", D, 15000)) return 0;
    }

    if (run_sa("Cay12_p2_n48", Dp2, 10000)) return 0;

    return 0;
}
