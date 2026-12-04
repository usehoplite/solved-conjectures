#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<vector<int>> out, in;
    Digraph(int n=0) : n(n), out(n), in(n) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        for (int x : out[u]) if (x == v) return;
        out[u].push_back(v);
        in[v].push_back(u);
    }
    bool has_arc(int u, int v) const {
        for (int x : out[u]) if (x == v) return true;
        return false;
    }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i].empty()) return false;
        return true;
    }
    bool is_sink_free() const {
        for (int i = 0; i < n; i++) if (out[i].empty()) return false;
        return true;
    }
    bool is_oriented() const {
        for (int u = 0; u < n; u++)
            for (int v : out[u])
                if (has_arc(v, u)) return false;
        return true;
    }
    bool is_sc() const {
        auto bfs = [&](const vector<vector<int>>& adj) {
            vector<int> vis(n, 0);
            queue<int> q; vis[0] = 1; q.push(0); int c = 1;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int v : adj[u]) if (!vis[v]) { vis[v] = 1; q.push(v); c++; }
            }
            return c == n;
        };
        return bfs(out) && bfs(in);
    }
    bool is_proper_coloring(const vector<int>& col, int k) const {
        for (int u = 0; u < n; u++) {
            if (col[u] < 0 || col[u] >= k) return false;
            for (int v : out[u]) if (col[u] == col[v]) return false;
        }
        return true;
    }
};

struct EvalRes {
    int delta, delta_plus;
    int szI, szNp, szS0, szSp, szT, szSafe;
};

EvalRes eval_safes0(const Digraph& D, const vector<int>& I_vec) {
    int n = D.n;
    vector<int> inI(n, 0), inNp(n, 0), inR(n, 0);
    for (int u : I_vec) inI[u] = 1;
    int szNp = 0;
    for (int u : I_vec)
        for (int v : D.out[u])
            if (!inI[v] && !inNp[v]) { inNp[v] = 1; szNp++; }
    for (int v = 0; v < n; v++) if (!inI[v] && !inNp[v]) inR[v] = 1;

    vector<int> S0, Sp, inS(n, 0), inSp(n, 0), inS0(n, 0);
    for (int v = 0; v < n; v++) {
        if (!inR[v]) continue;
        bool has_in = false;
        for (int u : D.in[v]) if (inR[u]) { has_in = true; break; }
        if (!has_in) {
            inS[v] = 1;
            bool has_out = false;
            for (int w : D.out[v]) if (inR[w]) { has_out = true; break; }
            if (has_out) { Sp.push_back(v); inSp[v] = 1; }
            else { S0.push_back(v); inS0[v] = 1; }
        }
    }
    vector<int> inT(n, 0);
    int szT = 0;
    for (int s : Sp)
        for (int w : D.out[s])
            if (inR[w] && !inS[w] && !inT[w]) { inT[w] = 1; szT++; }
    vector<int> inYp(n, 0);
    for (int v = 0; v < n; v++) if (inR[v] && !inS[v] && !inT[v]) inYp[v] = 1;

    auto run_fp = [&](bool incSp) {
        vector<int> inA(n, 0);
        for (int s : S0) inA[s] = 1;
        while (true) {
            vector<int> Isafe(n, 0);
            for (int u : I_vec) {
                bool ev = false;
                for (int w : D.in[u])
                    if (inYp[w] || inSp[w] || (inS0[w] && !inA[w])) { ev = true; break; }
                if (!ev) Isafe[u] = 1;
            }
            vector<int> dom1(n, 0);
            for (int u : I_vec) if (Isafe[u])
                for (int x : D.out[u]) dom1[x] = 1;
            if (incSp)
                for (int s : Sp)
                    for (int x : D.out[s]) dom1[x] = 1;
            bool ch = false;
            for (int s : S0) {
                if (!inA[s]) continue;
                bool ok = false;
                for (int x : D.in[s]) if (dom1[x]) { ok = true; break; }
                if (!ok) { inA[s] = 0; ch = true; }
            }
            if (!ch) break;
        }
        int cnt = 0;
        for (int s : S0) if (inA[s]) cnt++;
        return cnt;
    };
    int safe = run_fp(false), safe_p = run_fp(true);
    int szI = I_vec.size(), szS0 = S0.size(), szSp = Sp.size();
    int nosafe = szI - szNp + szS0 + szSp - szT;
    return {nosafe - 2 * safe, nosafe - 2 * safe_p, szI, szNp, szS0, szSp, szT, safe};
}

// 1. Check ALL subsets of C_0 in C_5[K_2<->] + oriented leaves (u_i -> z -> v_i, v_i -> z -> u_{i+1})
void test_c5_k2_oriented_leaves_subsets() {
    cout << "=== Target 1: C_5[K_2<->] + oriented leaves (mu, mv) — Full & ALL Subsets of C_0 ===\n";
    for (int mu = 0; mu <= 6; mu++) {
        for (int mv = 0; mv <= 6; mv++) {
            int n = 10 + 5 * mu + 5 * mv;
            if (n > 80) continue;
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < 5; i++) {
                col[i] = i; col[5 + i] = (i + 2) % 5;
                int ni = (i + 1) % 5;
                D.add_arc(i, ni); D.add_arc(i, 5 + ni);
                D.add_arc(5 + i, ni); D.add_arc(5 + i, 5 + ni);
                D.add_arc(i, 5 + i); D.add_arc(5 + i, i);
            }
            vector<int> c0_u1, c0_v0;
            int cur = 10;
            for (int i = 0; i < 5; i++) {
                for (int k = 0; k < mu; k++) {
                    int z = cur++; col[z] = (i + 4) % 5;
                    D.add_arc(i, z); D.add_arc(z, 5 + i);
                    if (col[z] == 0) c0_u1.push_back(z);
                }
                for (int k = 0; k < mv; k++) {
                    int z = cur++; col[z] = i;
                    D.add_arc(5 + i, z); D.add_arc(z, (i + 1) % 5);
                    if (col[z] == 0) c0_v0.push_back(z);
                }
            }
            int thr = (n % 2 == 0) ? 1 : 0;
            vector<int> C0;
            for (int v = 0; v < n; v++) if (col[v] == 0) C0.push_back(v);
            int full_dp = eval_safes0(D, C0).delta_plus;
            int best_sub_dp = 1e9;
            for (int hm = 0; hm < 4; hm++) {
                for (int a = 0; a <= (int)c0_u1.size(); a++) {
                    for (int b = 0; b <= (int)c0_v0.size(); b++) {
                        if (hm == 0 && a == 0 && b == 0) continue;
                        vector<int> I;
                        if (hm & 1) I.push_back(0);
                        if (hm & 2) I.push_back(8);
                        for (int k = 0; k < a; k++) I.push_back(c0_u1[k]);
                        for (int k = 0; k < b; k++) I.push_back(c0_v0[k]);
                        best_sub_dp = min(best_sub_dp, eval_safes0(D, I).delta_plus);
                    }
                }
            }
            if (best_sub_dp > thr || (full_dp > thr && n <= 25)) {
                cout << "  mu=" << mu << " mv=" << mv << " n=" << n << " thr=" << thr
                     << " full_d+=" << full_dp << " best_sub_d+=" << best_sub_dp
                     << (best_sub_dp > thr ? " *** ALL SUBSETS REFUTED ***" : " (full only)") << "\n";
            }
        }
    }
}

// 2. Exact ALL (m+1)^4 subset check on Oriented C_5[C_4] + (mu, mv) leaves!
void test_oriented_c5c4_minimal() {
    cout << "\n=== Target 1: Oriented C_5[C_4] + (mu, mv) — Minimizing Full & ALL-Subsets n ===\n";
    for (int mu = 0; mu <= 6; mu++) {
        for (int mv = 0; mv <= 6; mv++) {
            int nhubs = 20, n = nhubs + 10 * mu + 10 * mv;
            if (n > 140) continue;
            Digraph D(n);
            vector<int> col(n);
            auto uid = [&](int i, int a) { return 4 * i + 2 * a; };
            auto vid = [&](int i, int a) { return 4 * i + 2 * a + 1; };
            for (int i = 0; i < 5; i++) {
                col[uid(i, 0)] = col[uid(i, 1)] = i;
                col[vid(i, 0)] = col[vid(i, 1)] = (i + 2) % 5;
                D.add_arc(uid(i, 0), vid(i, 0)); D.add_arc(vid(i, 0), uid(i, 1));
                D.add_arc(uid(i, 1), vid(i, 1)); D.add_arc(vid(i, 1), uid(i, 0));
                int ni = (i + 1) % 5;
                for (int a = 0; a < 4; a++)
                    for (int b = 0; b < 4; b++)
                        D.add_arc(4 * i + a, 4 * ni + b);
            }
            vector<vector<int>> c0_g(4);
            int cur = nhubs;
            for (int i = 0; i < 5; i++) {
                for (int a = 0; a < 2; a++) {
                    for (int k = 0; k < mu; k++) {
                        int z = cur++; col[z] = (i + 4) % 5;
                        D.add_arc(uid(i, a), z); D.add_arc(z, vid(i, 0));
                        if (col[z] == 0) c0_g[2 + a].push_back(z);
                    }
                    for (int k = 0; k < mv; k++) {
                        int z = cur++; col[z] = i;
                        D.add_arc(vid(i, a), z); D.add_arc(z, uid((i + 1) % 5, 0));
                        if (col[z] == 0) c0_g[a].push_back(z);
                    }
                }
            }
            int thr = (n % 2 == 0) ? 1 : 0;
            vector<int> C0;
            for (int v = 0; v < n; v++) if (col[v] == 0) C0.push_back(v);
            int full_dp = eval_safes0(D, C0).delta_plus;
            if (full_dp <= thr) continue;
            // Check all subsets of C0 (for n <= 100 or mu==0 or mv==0)
            if (n <= 60 || (mu == 0 && mv <= 6) || (mv == 0 && mu <= 6) || (mu == 6 && mv == 6)) {
                int hubs[4] = {uid(0,0), uid(0,1), vid(3,0), vid(3,1)};
                int best_sub_dp = 1e9;
                // Note: c0_g[0] and c0_g[1] have size mv; c0_g[2] and c0_g[3] have size mu.
                for (int hm = 0; hm < 16; hm++) {
                    for (int a0 = 0; a0 <= mv; a0++)
                    for (int a1 = 0; a1 <= mv; a1++)
                    for (int b0 = 0; b0 <= mu; b0++)
                    for (int b1 = 0; b1 <= mu; b1++) {
                        if (hm == 0 && a0 == 0 && a1 == 0 && b0 == 0 && b1 == 0) continue;
                        vector<int> I;
                        for (int bit = 0; bit < 4; bit++) if ((hm >> bit) & 1) I.push_back(hubs[bit]);
                        for (int k = 0; k < a0; k++) I.push_back(c0_g[0][k]);
                        for (int k = 0; k < a1; k++) I.push_back(c0_g[1][k]);
                        for (int k = 0; k < b0; k++) I.push_back(c0_g[2][k]);
                        for (int k = 0; k < b1; k++) I.push_back(c0_g[3][k]);
                        int dp = eval_safes0(D, I).delta_plus;
                        if (dp < best_sub_dp) best_sub_dp = dp;
                    }
                }
                if (best_sub_dp > thr || n <= 50) {
                    cout << "  Oriented C5[C4] mu=" << mu << " mv=" << mv << " n=" << n << " thr=" << thr
                         << " full_d+=" << full_dp << " best_sub_d+=" << best_sub_dp
                         << (best_sub_dp > thr ? " *** ALL SUBSETS REFUTED ***" : " (full only)") << "\n";
                }
            }
        }
    }
}

// 3. Target 2: Can we break Seed 3 (max-cov Hall-out IS) or Maximal-IS on structured blowups?
// Test multi-group P_7 + leaves: each hub h in P_7 has k groups of m leaves pointing to h+s_1, ..., h+s_k!
void test_target2_multigroup_paley() {
    cout << "\n=== Target 2: Multi-group P_7 + leaves (trying to break ALL-IS / Seed 3) ===\n";
    int p = 7;
    vector<int> qr(p, 0);
    for (int x = 1; x < p; x++) qr[(x * x) % p] = 1;
    // 3 groups per hub, shifts = {2, 3, 5}, m leaves per group
    vector<int> shifts = {2, 3, 5};
    int m = 2;
    int n = p + p * (int)shifts.size() * m;
    Digraph D(n);
    for (int i = 0; i < p; i++)
        for (int j = 0; j < p; j++)
            if (i != j && qr[(j - i + p) % p]) D.add_arc(i, j);
    int cur = p;
    for (int i = 0; i < p; i++) {
        for (int s : shifts) {
            for (int k = 0; k < m; k++) {
                int z = cur++;
                D.add_arc(i, z);
                D.add_arc(z, (i + s) % p);
            }
        }
    }
    // Test 7-leaf IS picking 1 leaf of shift 2 from each hub
    vector<int> I7;
    for (int i = 0; i < p; i++) I7.push_back(p + i * 3 * m);
    auto r7 = eval_safes0(D, I7);
    auto r1 = eval_safes0(D, {0});
    cout << "  P_7 + 3 groups x 2 leaves (n=" << n << "): hub {0} delta=" << r1.delta
         << " | 7-leaf I7 delta=" << r7.delta << " (S0=" << r7.szS0 << " Sp=" << r7.szSp << " safe=" << r7.szSafe << ")\n";
}

int main() {
    test_c5_k2_oriented_leaves_subsets();
    test_oriented_c5c4_minimal();
    test_target2_multigroup_paley();
    return 0;
}
