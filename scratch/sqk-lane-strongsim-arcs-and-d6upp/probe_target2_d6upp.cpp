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

pair<int, int> eval_digraph_upp(const Digraph& D) {
    int max_upp = -1000000, nonneg = 0;
    for (int v = 0; v < D.n; ++v) {
        auto st = eval_upp_vertex(D, v);
        max_upp = max(max_upp, st.upp);
        if (st.upp >= 0) nonneg++;
    }
    return {max_upp, nonneg};
}

Digraph build_cayley_partners(int m, const vector<int>& S_gen, int q,
                              const vector<vector<vector<int>>>& p_targets) {
    int n = m * (1 + q);
    Digraph D(n);
    for (int h = 0; h < m; ++h) {
        for (int g : S_gen) D.add_arc(h, (h + g) % m);
        for (int j = 0; j < q; ++j) {
            int p = m + h * q + j;
            D.add_arc(h, p);
            for (int t : p_targets[h][j]) D.add_arc(p, t);
        }
    }
    return D;
}

int main() {
    {
        int m = 12, q = 3;
        vector<int> gen = {1, 3, 7};
        cout << "=== Diagnosing Cay(Z_12, {1,3,7}) + 3p ===\n";
        for (int s = 1; s < m; ++s) {
            vector<vector<vector<int>>> pt(m, vector<vector<int>>(q));
            for (int h = 0; h < m; ++h)
                for (int j = 0; j < q; ++j)
                    pt[h][j] = {(h + s) % m};
            auto D = build_cayley_partners(m, gen, q, pt);
            auto [mx, nn] = eval_digraph_upp(D);
            int h_mx = -999, p_mx = -999;
            for (int h = 0; h < m; ++h) h_mx = max(h_mx, eval_upp_vertex(D, h).upp);
            for (int p = m; p < D.n; ++p) p_mx = max(p_mx, eval_upp_vertex(D, p).upp);
            cout << "  shift s=" << s << ": max_U++=" << mx << " nonneg=" << nn
                 << " (hub_max=" << h_mx << ", part_max=" << p_mx << ")\n";
        }
    }

    cout << "\n=== Attacking Cay(Z_m, {a,b,c}) + 3p (m=8..24) with non-uniform partner routing ===\n";
    mt19937 rng(12345);
    int global_best_max = 1000, global_best_nn = 1000;
    string global_best_desc;

    for (int m = 8; m <= 24; ++m) {
        vector<vector<int>> bases;
        for (int a = 1; a < m; ++a) {
            if ((2 * a) % m == 0) continue;
            for (int b = a + 1; b < m; ++b) {
                if ((2 * b) % m == 0 || (a + b) % m == 0) continue;
                for (int c = b + 1; c < m; ++c) {
                    if ((2 * c) % m == 0 || (a + c) % m == 0 || (b + c) % m == 0) continue;
                    int g[3] = {a, b, c};
                    bool tri = false;
                    for (int i = 0; i < 3; ++i)
                        for (int j = 0; j < 3; ++j)
                            for (int k = 0; k < 3; ++k) {
                                if ((g[i] + g[j]) % m == g[k]) tri = true;
                                if ((g[i] + g[j] + g[k]) % m == 0) tri = true;
                            }
                    if (!tri) { bases.push_back({a, b, c}); break; }
                }
                if (bases.size() >= 5) break;
            }
            if (bases.size() >= 5) break;
        }
        if (bases.empty()) continue;

        for (auto& gen : bases) {
            int best_s = 1, best_u = 1000;
            for (int s = 1; s < m; ++s) {
                if (s == gen[0] || s == gen[1] || s == gen[2]) continue;
                vector<vector<vector<int>>> pt(m, vector<vector<int>>(3));
                for (int h = 0; h < m; ++h)
                    for (int j = 0; j < 3; ++j)
                        pt[h][j] = {(h + s) % m};
                auto D = build_cayley_partners(m, gen, 3, pt);
                auto [mx, nn] = eval_digraph_upp(D);
                if (mx < best_u) { best_u = mx; best_s = s; }
            }
            vector<vector<int>> pt1(m, vector<int>(3));
            for (int h = 0; h < m; ++h)
                for (int j = 0; j < 3; ++j)
                    pt1[h][j] = (h + best_s) % m;

            auto make_D = [&](const vector<vector<int>>& pt_cur) {
                vector<vector<vector<int>>> pt(m, vector<vector<int>>(3));
                for (int h = 0; h < m; ++h)
                    for (int j = 0; j < 3; ++j)
                        pt[h][j] = {pt_cur[h][j]};
                return build_cayley_partners(m, gen, 3, pt);
            };

            auto cur_eval = eval_digraph_upp(make_D(pt1));
            int b_mx = cur_eval.first, b_nn = cur_eval.second;
            for (int step = 0; step < 1200; ++step) {
                int h = rng() % m;
                int mode = rng() % 3;
                auto backup = pt1[h];
                if (mode == 0) {
                    int nt = rng() % m;
                    if (nt == h) nt = (h + 1) % m;
                    pt1[h][0] = pt1[h][1] = pt1[h][2] = nt;
                } else {
                    int j = rng() % 3;
                    int nt = rng() % m;
                    if (nt == h) nt = (h + 1) % m;
                    pt1[h][j] = nt;
                }
                auto ne = eval_digraph_upp(make_D(pt1));
                if (ne.first < cur_eval.first ||
                    (ne.first == cur_eval.first && ne.second <= cur_eval.second)) {
                    cur_eval = ne;
                    if (ne.first < b_mx || (ne.first == b_mx && ne.second < b_nn)) {
                        b_mx = ne.first; b_nn = ne.second;
                    }
                    if (b_mx < 0) {
                        cout << "!!! COUNTEREXAMPLE FOUND !!! m=" << m
                             << " gen={" << gen[0] << "," << gen[1] << "," << gen[2]
                             << "} max_U++=" << b_mx << "\n";
                        for (int hh = 0; hh < m; ++hh) {
                            cout << "  h=" << hh << " -> {" << pt1[hh][0] << "," << pt1[hh][1] << "," << pt1[hh][2] << "}\n";
                        }
                        return 0;
                    }
                } else {
                    pt1[h] = backup;
                }
            }
            if (b_mx < global_best_max || (b_mx == global_best_max && b_nn < global_best_nn)) {
                global_best_max = b_mx;
                global_best_nn = b_nn;
                global_best_desc = "m=" + to_string(m) + " gen={" + to_string(gen[0]) + "," +
                                   to_string(gen[1]) + "," + to_string(gen[2]) + "}";
                cout << "  NEW BEST: " << global_best_desc
                     << " max_U++=" << b_mx << " nonneg=" << b_nn << "/" << (4 * m) << "\n";
            }
        }
    }
    cout << "GLOBAL BEST across Cay(Z_m,3)+3p: " << global_best_desc
         << " max_U++=" << global_best_max << " nonneg=" << global_best_nn << "\n";
    return 0;
}
