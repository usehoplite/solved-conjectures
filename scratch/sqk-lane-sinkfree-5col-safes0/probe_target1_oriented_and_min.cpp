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
                for (int w : out[v])
                    if (w == u) return false;
        return true;
    }
    bool is_strongly_connected() const {
        if (n == 0) return true;
        auto bfs = [&](const vector<vector<int>>& adj) {
            vector<int> vis(n, 0);
            queue<int> q;
            vis[0] = 1; q.push(0);
            int cnt = 1;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int v : adj[u]) if (!vis[v]) { vis[v] = 1; q.push(v); cnt++; }
            }
            return cnt == n;
        };
        return bfs(out) && bfs(in);
    }
    bool is_proper_coloring(const vector<int>& col, int k) const {
        if ((int)col.size() != n) return false;
        for (int u = 0; u < n; u++) {
            if (col[u] < 0 || col[u] >= k) return false;
            for (int v : out[u]) if (col[u] == col[v]) return false;
        }
        return true;
    }
};

struct EvalRes {
    int delta, delta_plus;
    int szI, szNp, szS0, szSp, szT, szSafe, szSafePlus;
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

    auto run_fp = [&](bool include_Sp_2dom) {
        vector<int> inA(n, 0);
        for (int s : S0) inA[s] = 1;
        while (true) {
            vector<int> Isafe(n, 0);
            for (int u : I_vec) {
                bool evicted = false;
                for (int w : D.in[u]) {
                    if (inYp[w] || inSp[w] || (inS0[w] && !inA[w])) { evicted = true; break; }
                }
                if (!evicted) Isafe[u] = 1;
            }
            vector<int> dom1(n, 0);
            for (int u : I_vec) if (Isafe[u])
                for (int x : D.out[u]) dom1[x] = 1;
            if (include_Sp_2dom)
                for (int s : Sp)
                    for (int x : D.out[s]) dom1[x] = 1;
            bool changed = false;
            for (int s : S0) {
                if (!inA[s]) continue;
                bool ok = false;
                for (int x : D.in[s]) if (dom1[x]) { ok = true; break; }
                if (!ok) { inA[s] = 0; changed = true; }
            }
            if (!changed) break;
        }
        int cnt = 0;
        for (int s : S0) if (inA[s]) cnt++;
        return cnt;
    };
    int safe = run_fp(false), safe_plus = run_fp(true);
    int szI = I_vec.size(), szS0 = S0.size(), szSp = Sp.size();
    return {szI - szNp + szS0 + szSp - szT - 2 * safe,
            szI - szNp + szS0 + szSp - szT - 2 * safe_plus,
            szI, szNp, szS0, szSp, szT, safe, safe_plus};
}

// 1. Oriented C_5[C_4] + m leaves/hub:
// Bag B_i (i=0..4) has 4 hubs: u_{i,0}, v_{i,0}, u_{i,1}, v_{i,1} in directed C_4:
// u_{i,0} -> v_{i,0} -> u_{i,1} -> v_{i,1} -> u_{i,0}.
// Colors: col(u_{i,*}) = i, col(v_{i,*}) = (i+2)%5.
// B_i -> B_{i+1} (all 16 arcs).
// Leaves of v_{i,a}: color i, point to u_{i+1, 0} (color i+1 != i).
// Leaves of u_{i,a}: color (i+4)%5, point to v_{i, 0} (color (i+2)%5 != (i+4)%5).
void test_c5_c4_oriented(int m) {
    int nhubs = 20;
    int n = nhubs + nhubs * m;
    Digraph D(n);
    vector<int> col(n);
    auto uid = [&](int i, int a) { return 4 * i + 2 * a; };
    auto vid = [&](int i, int a) { return 4 * i + 2 * a + 1; };
    for (int i = 0; i < 5; i++) {
        col[uid(i, 0)] = col[uid(i, 1)] = i;
        col[vid(i, 0)] = col[vid(i, 1)] = (i + 2) % 5;
        D.add_arc(uid(i, 0), vid(i, 0));
        D.add_arc(vid(i, 0), uid(i, 1));
        D.add_arc(uid(i, 1), vid(i, 1));
        D.add_arc(vid(i, 1), uid(i, 0));
        int ni = (i + 1) % 5;
        for (int a = 0; a < 4; a++)
            for (int b = 0; b < 4; b++)
                D.add_arc(4 * i + a, 4 * ni + b);
    }
    int cur = nhubs;
    for (int i = 0; i < 5; i++) {
        for (int a = 0; a < 2; a++) {
            // leaves of u_{i,a}: color (i+4)%5, point to v_{i,0}
            for (int k = 0; k < m; k++) {
                int z = cur++;
                col[z] = (i + 4) % 5;
                D.add_arc(uid(i, a), z);
                D.add_arc(z, vid(i, 0));
            }
            // leaves of v_{i,a}: color i, point to u_{i+1,0}
            for (int k = 0; k < m; k++) {
                int z = cur++;
                col[z] = i;
                D.add_arc(vid(i, a), z);
                D.add_arc(z, uid((i + 1) % 5, 0));
            }
        }
    }
    int thr = (n % 2 == 0) ? 1 : 0;
    int min_d = 1e9, min_dp = 1e9;
    for (int c = 0; c < 5; c++) {
        vector<int> C;
        for (int v = 0; v < n; v++) if (col[v] == c) C.push_back(v);
        auto r = eval_safes0(D, C);
        min_d = min(min_d, r.delta);
        min_dp = min(min_dp, r.delta_plus);
    }
    // 4-hub subset of C0: {u_{0,0}, u_{0,1}, v_{3,0}, v_{3,1}}
    auto rh = eval_safes0(D, {uid(0,0), uid(0,1), vid(3,0), vid(3,1)});
    cout << "Oriented C5[C4] m=" << m << " n=" << n << " thr=" << thr
         << " sf=" << D.is_source_free() << " skf=" << D.is_sink_free()
         << " sc=" << D.is_strongly_connected() << " ori=" << D.is_oriented()
         << " 5col=" << D.is_proper_coloring(col, 5)
         << " | min_d=" << min_d << " min_d+=" << min_dp
         << (min_dp > thr ? " *** REFUTED ***" : "")
         << " | hub-subset=" << rh.delta << "\n";
}

// 2. Shrink digon C_5[K_2<->] with unequal leaf counts (m_u on u_i, m_v on v_i, or asymmetric)
void test_c5_k2_asymmetric() {
    cout << "\n--- Minimizing n for digon C_5[K_2<->] + leaves ---\n";
    // Try giving leaves ONLY to v_i or u_i, or varying per hub!
    int best_n = 1e9;
    for (int mu = 0; mu <= 5; mu++) {
        for (int mv = 0; mv <= 5; mv++) {
            int n = 10 + 5 * mu + 5 * mv;
            if (n > 40) continue;
            Digraph D(n);
            vector<int> col(n);
            for (int i = 0; i < 5; i++) {
                col[i] = i; col[5 + i] = (i + 2) % 5;
                int ni = (i + 1) % 5;
                D.add_arc(i, ni); D.add_arc(i, 5 + ni);
                D.add_arc(5 + i, ni); D.add_arc(5 + i, 5 + ni);
                D.add_arc(i, 5 + i); D.add_arc(5 + i, i);
            }
            int cur = 10;
            for (int i = 0; i < 5; i++) {
                for (int k = 0; k < mu; k++) {
                    int z = cur++; col[z] = (i + 4) % 5;
                    D.add_arc(i, z); D.add_arc(z, i);
                }
                for (int k = 0; k < mv; k++) {
                    int z = cur++; col[z] = i;
                    D.add_arc(5 + i, z); D.add_arc(z, 5 + i);
                }
            }
            int thr = (n % 2 == 0) ? 1 : 0;
            int min_dp = 1e9;
            for (int c = 0; c < 5; c++) {
                vector<int> C;
                for (int v = 0; v < n; v++) if (col[v] == c) C.push_back(v);
                min_dp = min(min_dp, eval_safes0(D, C).delta_plus);
            }
            if (min_dp > thr) {
                cout << "  mu=" << mu << " mv=" << mv << " n=" << n << " thr=" << thr
                     << " min_d+=" << min_dp << " *** REFUTED ***\n";
                best_n = min(best_n, n);
            }
        }
    }
    cout << "Best symmetric digon n = " << best_n << "\n";
}

// 3. Try oriented C_5[K_2->] where ONLY leaves of v_i exist or where we add minimal oriented core!
// Even better: C_5 with 15 hubs? No, let's also try C_5[K_2<->] with oriented leaves (u_i leaf -> v_i, v_i leaf -> u_{i+1})!
void test_c5_k2_oriented_leaves() {
    cout << "\n--- Testing C_5[K_2<->] with ORIENTED leaves ---\n";
    for (int m = 1; m <= 5; m++) {
        int n = 10 + 10 * m;
        Digraph D(n);
        vector<int> col(n);
        for (int i = 0; i < 5; i++) {
            col[i] = i; col[5 + i] = (i + 2) % 5;
            int ni = (i + 1) % 5;
            D.add_arc(i, ni); D.add_arc(i, 5 + ni);
            D.add_arc(5 + i, ni); D.add_arc(5 + i, 5 + ni);
            D.add_arc(i, 5 + i); D.add_arc(5 + i, i);
        }
        int cur = 10;
        for (int i = 0; i < 5; i++) {
            for (int k = 0; k < m; k++) {
                int z = cur++; col[z] = (i + 4) % 5;
                D.add_arc(i, z); D.add_arc(z, 5 + i);
            }
            for (int k = 0; k < m; k++) {
                int z = cur++; col[z] = i;
                D.add_arc(5 + i, z); D.add_arc(z, (i + 1) % 5);
            }
        }
        int thr = (n % 2 == 0) ? 1 : 0;
        int min_d = 1e9, min_dp = 1e9;
        for (int c = 0; c < 5; c++) {
            vector<int> C;
            for (int v = 0; v < n; v++) if (col[v] == c) C.push_back(v);
            auto r = eval_safes0(D, C);
            min_d = min(min_d, r.delta);
            min_dp = min(min_dp, r.delta_plus);
        }
        cout << "  m=" << m << " n=" << n << " thr=" << thr
             << " min_d=" << min_d << " min_d+=" << min_dp
             << (min_dp > thr ? " *** REFUTED ***" : "") << "\n";
    }
}

int main() {
    for (int m = 1; m <= 5; m++) test_c5_c4_oriented(m);
    test_c5_k2_asymmetric();
    test_c5_k2_oriented_leaves();
    return 0;
}
