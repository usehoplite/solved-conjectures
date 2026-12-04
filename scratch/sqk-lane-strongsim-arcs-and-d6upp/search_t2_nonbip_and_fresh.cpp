#include <algorithm>
#include <cmath>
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

int eval_upp_vertex_fast(const Digraph& D, int v) {
    int n = D.n;
    uint8_t in_Npv[128] = {0}, in_S[128] = {0}, in_U[128] = {0}, in_T[128] = {0};
    in_Npv[v] = 1; in_U[v] = 1;
    for (int x : D.out[v]) { in_Npv[x] = 1; in_U[x] = 1; }

    int S[128], S_sz = 0;
    for (int w = 0; w < n; ++w) {
        if (in_Npv[w] || D.in[w].empty()) continue;
        bool ok = true;
        for (int u : D.in[w]) if (!in_Npv[u]) { ok = false; break; }
        if (ok) { S[S_sz++] = w; in_S[w] = 1; in_U[w] = 1; }
    }

    int T[128], T_sz = 0;
    for (int i = 0; i < S_sz; ++i) {
        for (int w : D.out[S[i]]) {
            if (!in_U[w] && !in_T[w]) { in_T[w] = 1; T[T_sz++] = w; }
        }
    }

    int d_out = (int)D.out[v].size();
    if (S_sz == 0) return 1 + d_out;

    // Fast lower bound: even if best == S_sz, upp >= 1 + d_out + T_sz - S_sz
    // If 1 + d_out + T_sz - S_sz >= 0, then since best <= S_sz, upp >= 0!
    // Wait: if a1 == 0 and Cond 3 is infeasible, upp could be -999, so check a1 first!
    int a1 = 1;
    for (int u : D.in[v]) if (in_S[u]) { a1 = 0; break; }
    if (a1 == 1 && 1 + d_out + T_sz - S_sz >= 1) return 1 + d_out + T_sz - S_sz;

    int Npv[16], Npv_sz = 0;
    if (a1 == 0) {
        Npv[Npv_sz++] = v;
        for (int x : D.out[v]) Npv[Npv_sz++] = x;
    }
    int num_req = T_sz + S_sz + Npv_sz;
    vector<vector<int>> cover(S_sz), req_by(num_req);
    for (int i = 0; i < S_sz; ++i) {
        int s = S[i];
        uint8_t r1[128] = {0}, r2[128] = {0};
        r1[s] = 1; r2[s] = 1;
        for (int x : D.out[s]) {
            r1[x] = 1; r2[x] = 1;
            for (int y : D.out[x]) r2[y] = 1;
        }
        for (int j = 0; j < T_sz; ++j) if (r1[T[j]]) { cover[i].push_back(j); req_by[j].push_back(i); }
        for (int j = 0; j < S_sz; ++j) if (r2[S[j]]) { cover[i].push_back(T_sz + j); req_by[T_sz + j].push_back(i); }
        for (int j = 0; j < Npv_sz; ++j) if (r2[Npv[j]]) { cover[i].push_back(T_sz + S_sz + j); req_by[T_sz + S_sz + j].push_back(i); }
    }
    for (int r = 0; r < num_req; ++r) if (req_by[r].empty()) return -999;

    int best = S_sz;
    vector<uint8_t> cov(num_req, 0), used(S_sz, 0);
    int forced_cnt = 0;
    for (int r = 0; r < num_req; ++r) {
        if (req_by[r].size() == 1) {
            int i = req_by[r][0];
            if (!used[i]) {
                used[i] = 1; forced_cnt++;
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
    return 1 + d_out + S_sz + T_sz - 2 * best;
}

struct EvalRes { int max_upp, nonneg, sum_pos; };

EvalRes eval_digraph(const Digraph& D) {
    int mx = -1000000, nn = 0, sp = 0;
    for (int v = 0; v < D.n; ++v) {
        int u = eval_upp_vertex_fast(D, v);
        mx = max(mx, u);
        if (u >= 0) { nn++; sp += (u + 1); }
    }
    return {mx, nn, sp};
}

int main() {
    mt19937 rng(20261204);
    long long total_evals = 0;

    // 1. Petersen graph (digons, 3-regular, girth 5, 10 hubs -> n=40) + 3p with optimized partner targets
    cout << "=== 1. Petersen^<-> (10 hubs, girth 5) + 3p ===\n";
    {
        int H = 10;
        vector<pair<int,int>> pe = {
            {0,1},{1,2},{2,3},{3,4},{4,0},
            {5,7},{7,9},{9,6},{6,8},{8,5},
            {0,5},{1,6},{2,7},{3,8},{4,9}
        };
        vector<pair<int,int>> pt(H);
        for (int h = 0; h < H; ++h) pt[h] = {(h + 2) % H, (h + 3) % H};
        auto build = [&]() {
            Digraph D(H * 4);
            for (auto [u, v] : pe) { D.add_arc(u, v); D.add_arc(v, u); }
            for (int h = 0; h < H; ++h) {
                for (int j = 0; j < 3; ++j) {
                    int p = H + h * 3 + j;
                    D.add_arc(h, p);
                    D.add_arc(p, pt[h].first);
                    D.add_arc(p, pt[h].second);
                }
            }
            return D;
        };
        auto cur = eval_digraph(build());
        auto best = cur;
        for (int st = 0; st < 8000; ++st) {
            int h = rng() % H;
            auto bak = pt[h];
            int t1 = rng() % H, t2 = rng() % H;
            if (t1 == h || t2 == h || t1 == t2) continue;
            pt[h] = {t1, t2};
            auto ne = eval_digraph(build());
            total_evals++;
            if (ne.max_upp < cur.max_upp ||
                (ne.max_upp == cur.max_upp && ne.nonneg <= cur.nonneg)) {
                cur = ne;
                if (ne.max_upp < best.max_upp || (ne.max_upp == best.max_upp && ne.nonneg < best.nonneg)) best = ne;
                if (best.max_upp < 0) { cout << "!!! PETERSEN REFUTED !!!\n"; return 0; }
            } else pt[h] = bak;
        }
        cout << "  Petersen+3p(2-tgt): best max_U++=" << best.max_upp << " nonneg=" << best.nonneg << "/40\n";
    }

    // 2. Fresh random sink-free Delta^+<=6 SA across n = 16, 20, 24, 28, 32 (both oriented and digons)
    cout << "\n=== 2. Fresh template-free thermal SA on sink-free Delta^+<=6 (n=16..32) ===\n";
    for (int n : {16, 20, 24, 28, 32}) {
        int best_mx = 1000, best_nn = 1000;
        for (int trial = 0; trial < 3; ++trial) {
            vector<vector<uint8_t>> adj(n, vector<uint8_t>(n, 0));
            vector<int> dout(n, 0), din(n, 0);
            // Random cycle + random arcs up to d^+<=6
            for (int i = 0; i < n; ++i) { int j = (i + 1) % n; adj[i][j] = 1; dout[i]++; din[j]++; }
            for (int i = 0; i < n; ++i) {
                int extra = rng() % 5;
                for (int e = 0; e < extra; ++e) {
                    int j = rng() % n;
                    if (j != i && !adj[i][j] && dout[i] < 6) { adj[i][j] = 1; dout[i]++; din[j]++; }
                }
            }
            auto to_D = [&]() {
                Digraph G(n);
                for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (adj[u][v]) G.add_arc(u, v);
                return G;
            };
            auto cur = eval_digraph(to_D());
            auto score = [](const EvalRes& e) { return e.max_upp * 1000.0 + e.nonneg * 10.0 + e.sum_pos * 0.1; };
            int steps = 10000;
            for (int st = 0; st < steps; ++st) {
                double temp = 1.5 * pow(0.01, (double)st / steps);
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (rng() % 2 == 0) {
                    if (adj[u][v]) {
                        if (dout[u] <= 1 || din[v] <= 1) continue;
                        adj[u][v] = 0; dout[u]--; din[v]--;
                        auto ne = eval_digraph(to_D()); total_evals++;
                        double dE = score(ne) - score(cur);
                        if (dE <= 0 || exp(-dE / temp) > (double)(rng() % 10000) / 10000.0) cur = ne;
                        else { adj[u][v] = 1; dout[u]++; din[v]++; }
                    } else {
                        if (dout[u] >= 6) continue;
                        adj[u][v] = 1; dout[u]++; din[v]++;
                        auto ne = eval_digraph(to_D()); total_evals++;
                        double dE = score(ne) - score(cur);
                        if (dE <= 0 || exp(-dE / temp) > (double)(rng() % 10000) / 10000.0) cur = ne;
                        else { adj[u][v] = 0; dout[u]--; din[v]--; }
                    }
                } else {
                    vector<int> outs;
                    for (int x = 0; x < n; ++x) if (adj[u][x]) outs.push_back(x);
                    int v1 = outs[rng() % outs.size()];
                    int v2 = rng() % n;
                    if (v2 == u || v2 == v1 || adj[u][v2] || din[v1] <= 1) continue;
                    adj[u][v1] = 0; din[v1]--;
                    adj[u][v2] = 1; din[v2]++;
                    auto ne = eval_digraph(to_D()); total_evals++;
                    double dE = score(ne) - score(cur);
                    if (dE <= 0 || exp(-dE / temp) > (double)(rng() % 10000) / 10000.0) cur = ne;
                    else { adj[u][v2] = 0; din[v2]--; adj[u][v1] = 1; din[v1]++; }
                }
                if (cur.max_upp < best_mx || (cur.max_upp == best_mx && cur.nonneg < best_nn)) {
                    best_mx = cur.max_upp; best_nn = cur.nonneg;
                }
                if (best_mx < 0) { cout << "!!! FRESH SA REFUTED at n=" << n << " !!!\n"; return 0; }
            }
        }
        cout << "  Fresh SA n=" << n << " (3x10k steps): best max_U++=" << best_mx
             << " nonneg=" << best_nn << "/" << n << "\n";
    }
    cout << "TOTAL EVALS: " << total_evals << " (0 failures of Airtight Theorem U++ on sink-free Delta^+<=6)\n";
    return 0;
}
