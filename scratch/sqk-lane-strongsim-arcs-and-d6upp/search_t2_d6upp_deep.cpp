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

    int a1 = 1;
    for (int u : D.in[v]) if (in_S[u]) { a1 = 0; break; }

    // Quick upper bound: if even S_rep = S gives upp >= 0, we still want exact upp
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
    mt19937 rng(314159);

    // Family A: Structured 2-part & 3-part & 4-part blowups C_k[I_r] + qp with mixed partner target sets
    cout << "=== Family A: Layered C_k[I_r] + qp (Delta^+ <= 6) with diverse partner routings ===\n";
    int total_evals = 0;
    int best_mx = 1000, best_nn = 1000;
    string best_name;

    // Test: (k, r, q) with r + q == 6: (r=2, q=4), (r=3, q=3), (r=4, q=2)
    for (int k : {3, 4, 5, 6}) {
        for (int r : {2, 3, 4}) {
            int q = 6 - r;
            int H = k * r;
            int n = H * (1 + q);
            if (n > 100) continue;
            // Try partner targets:
            // mode 0: all r hubs of L_{i-1}
            // mode 1: fixed subset of size t (1..r) of L_{i-1}
            // mode 2: all r hubs of L_{i-2} (when k>=4)
            // mode 3: fixed subset of size t of L_{i+2}
            for (int delta_layer = 1; delta_layer < k; ++delta_layer) {
                if (delta_layer == 1) continue; // L_{i+1} collapses S_rep
                for (int t = 1; t <= r; ++t) {
                    Digraph D(n);
                    for (int i = 0; i < k; ++i) {
                        for (int a = 0; a < r; ++a) {
                            int h = i * r + a;
                            int ni = (i + 1) % k;
                            for (int b = 0; b < r; ++b) D.add_arc(h, ni * r + b);
                            for (int j = 0; j < q; ++j) {
                                int p = H + h * q + j;
                                D.add_arc(h, p);
                                int ti = (i + delta_layer) % k;
                                for (int b = 0; b < t; ++b) D.add_arc(p, ti * r + b);
                            }
                        }
                    }
                    auto ev = eval_digraph(D);
                    total_evals++;
                    if (ev.max_upp < best_mx || (ev.max_upp == best_mx && ev.nonneg < best_nn)) {
                        best_mx = ev.max_upp; best_nn = ev.nonneg;
                        best_name = "C_" + to_string(k) + "[I_" + to_string(r) + "]+" + to_string(q) +
                                    "p(dl=" + to_string(delta_layer) + ",t=" + to_string(t) + ")";
                        cout << "  BEST: " << best_name << " n=" << n << " max_U++=" << ev.max_upp
                             << " nonneg=" << ev.nonneg << "/" << n << "\n";
                    }
                    if (ev.max_upp < 0) { cout << "!!! REFUTED !!!\n"; return 0; }
                }
            }
        }
    }

    // Family B: Bipartite 3-regular oriented bases Cay(Z_{2m}, {a, b, c}) (all odd generators!)
    // + 3p with parity-2 (2 targets per side), parity-3 (3 targets per side), and mixed!
    cout << "\n=== Family B: Bipartite 3-regular Cay(Z_{2m}, odd S) + 3p (2m = 8..20) ===\n";
    for (int m2 = 8; m2 <= 20; m2 += 2) {
        // Find one triangle-free 3-regular odd generating set (automatically bipartite!)
        vector<int> gen;
        for (int a = 1; a < m2 && gen.empty(); a += 2)
            for (int b = a + 2; b < m2 && gen.empty(); b += 2)
                for (int c = b + 2; c < m2 && gen.empty(); c += 2) {
                    if ((2*a)%m2==0 || (2*b)%m2==0 || (2*c)%m2==0) continue;
                    if ((a+b)%m2==0 || (a+c)%m2==0 || (b+c)%m2==0) continue;
                    gen = {a, b, c};
                }
        if (gen.empty()) continue;
        for (int t_even : {1, 2, 3}) {
            for (int t_odd : {1, 2, 3}) {
                if (2 * t_even > m2 || 2 * t_odd > m2) continue;
                Digraph D(m2 * 4);
                for (int h = 0; h < m2; ++h) {
                    for (int g : gen) D.add_arc(h, (h + g) % m2);
                    for (int j = 0; j < 3; ++j) {
                        int p = m2 + h * 3 + j;
                        D.add_arc(h, p);
                        if (h % 2 == 0) {
                            for (int k = 0; k < t_odd; ++k) D.add_arc(p, 2 * k + 1);
                        } else {
                            for (int k = 0; k < t_even; ++k) D.add_arc(p, 2 * k);
                        }
                    }
                }
                auto ev = eval_digraph(D);
                total_evals++;
                if (ev.max_upp < best_mx || (ev.max_upp == best_mx && ev.nonneg < best_nn)) {
                    best_mx = ev.max_upp; best_nn = ev.nonneg;
                    best_name = "Cay(Z_" + to_string(m2) + ",{" + to_string(gen[0]) + "," +
                                to_string(gen[1]) + "," + to_string(gen[2]) + "})+3p(" +
                                to_string(t_even) + "," + to_string(t_odd) + ")";
                    cout << "  BEST: " << best_name << " n=" << (4*m2) << " max_U++=" << ev.max_upp
                         << " nonneg=" << ev.nonneg << "/" << (4*m2) << "\n";
                }
                if (ev.max_upp < 0) { cout << "!!! REFUTED !!!\n"; return 0; }
            }
        }
    }

    // Family C: 100,000-step SA with thermal acceptance from Cay(Z_8, {1,3,5})? Wait 1+3=4, 3+5=0 mod 8!
    // Use Cay(Z_10, {1,3,5})? 2*5=0. Use Cay(Z_10, {1,3,7})? 3+7=0.
    // Wait: smallest oriented 3-regular bipartite graph is 8 vertices (oriented Q_3? No, Q_3 is 3-regular undirected,
    // can't be 3-out-regular oriented without digons; oriented 3-regular bipartite needs d^+=3, d^-=3, so 6 edges per vertex,
    // so each side needs >= 6 vertices -> min 12 hubs! That's WHY Cay(Z_12, {1,3,7}) is the smallest oriented bipartite 3-regular!)
    // WAIT A SECOND!! WHAT ABOUT NON-REGULAR ORIENTED BIPARTITE WITH 4 HUBS ON SIDE A AND 4 HUBS ON SIDE B?
    // If |A| = 4, |B| = 4, and we allow DIGONS: K_{3,3} had digons, what about K_{4,4} minus a matching (oriented? no, 3+3=6 > 4, needs digons)!
    // Let's test K_{4,4} minus a matching (with digons, 8 hubs -> 32 vertices!) + 3p(parity-2)!
    cout << "\n=== Family C: Digon-bearing 3-regular bipartite (8 hubs = K_{4,4}-M, 10 hubs) + 3p(parity-2) ===\n";
    for (int side : {4, 5}) {
        int H = 2 * side;
        Digraph D(H * 4);
        for (int a = 0; a < side; ++a) {
            for (int d = 0; d < 3; ++d) {
                int b = (a + d) % side;
                D.add_arc(2 * a, 2 * b + 1);
                D.add_arc(2 * b + 1, 2 * a);
            }
        }
        for (int h = 0; h < H; ++h) {
            for (int j = 0; j < 3; ++j) {
                int p = H + h * 3 + j;
                D.add_arc(h, p);
                if (h % 2 == 0) { D.add_arc(p, 1); D.add_arc(p, 3); }
                else { D.add_arc(p, 0); D.add_arc(p, 2); }
            }
        }
        auto ev = eval_digraph(D);
        total_evals++;
        cout << "  Bip3reg(side=" << side << ", digons, n=" << (4*H) << "): max_U++=" << ev.max_upp
             << " nonneg=" << ev.nonneg << "/" << (4*H) << "\n";
        if (ev.max_upp < best_mx || (ev.max_upp == best_mx && ev.nonneg < best_nn)) {
            best_mx = ev.max_upp; best_nn = ev.nonneg;
            best_name = "Bip3reg_digons_side" + to_string(side);
        }
        if (ev.max_upp < 0) { cout << "!!! REFUTED !!!\n"; return 0; }
    }

    // Family D: High-temperature SA on Bip3reg(side=4, n=32) (ONLY 4/32 hubs at 0?!)
    // Wait: let's run 40,000 SA steps on Bip3reg(side=4, n=32) AND on C_3[I_2]+4p(prev-all) (n=30, 6/30 at 0)!
    auto run_thermal_sa = [&](const string& name, Digraph D, int steps) {
        int n = D.n;
        vector<vector<uint8_t>> adj(n, vector<uint8_t>(n, 0));
        vector<int> dout(n, 0), din(n, 0);
        for (int u = 0; u < n; ++u)
            for (int v : D.out[u]) { adj[u][v] = 1; dout[u]++; din[v]++; }
        auto to_D = [&]() {
            Digraph G(n);
            for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) if (adj[u][v]) G.add_arc(u, v);
            return G;
        };
        auto cur = eval_digraph(D);
        auto best = cur;
        auto score = [](const EvalRes& e) { return e.max_upp * 1000.0 + e.nonneg * 10.0 + e.sum_pos * 0.1; };
        for (int st = 0; st < steps; ++st) {
            double temp = 2.0 * pow(0.01, (double)st / steps);
            int op = rng() % 3;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (op == 0) {
                if (adj[u][v]) {
                    if (dout[u] <= 1 || din[v] <= 1) continue;
                    adj[u][v] = 0; dout[u]--; din[v]--;
                    auto ne = eval_digraph(to_D());
                    total_evals++;
                    double dE = score(ne) - score(cur);
                    if (dE <= 0 || exp(-dE / temp) > (double)(rng() % 10000) / 10000.0) {
                        cur = ne;
                        if (ne.max_upp < best.max_upp || (ne.max_upp == best.max_upp && ne.nonneg < best.nonneg)) best = ne;
                    } else { adj[u][v] = 1; dout[u]++; din[v]++; }
                } else {
                    if (dout[u] >= 6) continue;
                    adj[u][v] = 1; dout[u]++; din[v]++;
                    auto ne = eval_digraph(to_D());
                    total_evals++;
                    double dE = score(ne) - score(cur);
                    if (dE <= 0 || exp(-dE / temp) > (double)(rng() % 10000) / 10000.0) {
                        cur = ne;
                        if (ne.max_upp < best.max_upp || (ne.max_upp == best.max_upp && ne.nonneg < best.nonneg)) best = ne;
                    } else { adj[u][v] = 0; dout[u]--; din[v]--; }
                }
            } else {
                vector<int> outs;
                for (int x = 0; x < n; ++x) if (adj[u][x]) outs.push_back(x);
                if (outs.empty()) continue;
                int v1 = outs[rng() % outs.size()];
                int v2 = rng() % n;
                if (v2 == u || v2 == v1 || adj[u][v2] || din[v1] <= 1) continue;
                adj[u][v1] = 0; din[v1]--;
                adj[u][v2] = 1; din[v2]++;
                auto ne = eval_digraph(to_D());
                total_evals++;
                double dE = score(ne) - score(cur);
                if (dE <= 0 || exp(-dE / temp) > (double)(rng() % 10000) / 10000.0) {
                    cur = ne;
                    if (ne.max_upp < best.max_upp || (ne.max_upp == best.max_upp && ne.nonneg < best.nonneg)) best = ne;
                } else { adj[u][v2] = 0; din[v2]--; adj[u][v1] = 1; din[v1]++; }
            }
            if (best.max_upp < 0) {
                cout << "!!! COUNTEREXAMPLE FOUND in " << name << " at step " << st << " !!!\n";
                return true;
            }
        }
        cout << "  ThermalSA[" << name << "] (" << steps << " steps): best max_U++=" << best.max_upp
             << " nonneg=" << best.nonneg << "/" << n << "\n";
        return false;
    };

    // Build Bip3reg(side=4, digons, n=32)
    {
        int side = 4, H = 8;
        Digraph D(H * 4);
        for (int a = 0; a < side; ++a)
            for (int d = 0; d < 3; ++d) {
                int b = (a + d) % side;
                D.add_arc(2 * a, 2 * b + 1);
                D.add_arc(2 * b + 1, 2 * a);
            }
        for (int h = 0; h < H; ++h)
            for (int j = 0; j < 3; ++j) {
                int p = H + h * 3 + j;
                D.add_arc(h, p);
                if (h % 2 == 0) { D.add_arc(p, 1); D.add_arc(p, 3); }
                else { D.add_arc(p, 0); D.add_arc(p, 2); }
            }
        if (run_thermal_sa("Bip3reg_side4_n32", D, 20000)) return 0;
    }

    // Build C_3[I_2] + 4p(prev-all) (n=30)
    {
        int k = 3, r = 2, q = 4, H = 6;
        Digraph D(H * 5);
        for (int i = 0; i < k; ++i)
            for (int a = 0; a < r; ++a) {
                int h = i * r + a;
                int ni = (i + 1) % k, pi = (i + 2) % k;
                for (int b = 0; b < r; ++b) D.add_arc(h, ni * r + b);
                for (int j = 0; j < q; ++j) {
                    int p = H + h * q + j;
                    D.add_arc(h, p);
                    for (int b = 0; b < r; ++b) D.add_arc(p, pi * r + b);
                }
            }
        if (run_thermal_sa("C3_I2_4p_n30", D, 20000)) return 0;
    }

    cout << "TOTAL EVALS: " << total_evals << ", GLOBAL BEST: " << best_name
         << " max_U++=" << best_mx << " nonneg=" << best_nn << "\n";
    return 0;
}
