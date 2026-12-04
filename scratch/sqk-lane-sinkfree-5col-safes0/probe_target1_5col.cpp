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
    int delta;
    int delta_plus;
    int szI, szNp, szS0, szSp, szT, szSafe, szSafePlus;
};

EvalRes eval_safes0(const Digraph& D, const vector<int>& I_vec) {
    int n = D.n;
    vector<int> inI(n, 0), inNp(n, 0), inR(n, 0);
    for (int u : I_vec) inI[u] = 1;
    int szNp = 0;
    for (int u : I_vec) {
        for (int v : D.out[u]) {
            if (!inI[v] && !inNp[v]) {
                inNp[v] = 1;
                szNp++;
            }
        }
    }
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
    for (int s : Sp) {
        for (int w : D.out[s]) {
            if (inR[w] && !inS[w] && !inT[w]) {
                inT[w] = 1;
                szT++;
            }
        }
    }
    vector<int> inYp(n, 0);
    for (int v = 0; v < n; v++) {
        if (inR[v] && !inS[v] && !inT[v]) inYp[v] = 1;
    }

    auto run_fp = [&](bool include_Sp_2dom) {
        vector<int> inA(n, 0);
        for (int s : S0) inA[s] = 1;
        while (true) {
            vector<int> Isafe(n, 0);
            for (int u : I_vec) {
                bool evicted = false;
                for (int w : D.in[u]) {
                    if (inYp[w] || inSp[w] || (inS0[w] && !inA[w])) {
                        evicted = true;
                        break;
                    }
                }
                if (!evicted) Isafe[u] = 1;
            }
            vector<int> dom1(n, 0);
            for (int u : I_vec) if (Isafe[u]) {
                for (int x : D.out[u]) dom1[x] = 1;
            }
            if (include_Sp_2dom) {
                for (int s : Sp) {
                    for (int x : D.out[s]) dom1[x] = 1;
                }
            }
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

    int safe = run_fp(false);
    int safe_plus = run_fp(true);
    int szI = (int)I_vec.size();
    int szS0 = (int)S0.size();
    int szSp = (int)Sp.size();
    int delta = szI - szNp + (szS0 + szSp) - szT - 2 * safe;
    int delta_plus = szI - szNp + (szS0 + szSp) - szT - 2 * safe_plus;
    return {delta, delta_plus, szI, szNp, szS0, szSp, szT, safe, safe_plus};
}

// Mode 0: digon C_5[K_2<->] + m leaves/hub with digon z->h
// Mode 1: oriented C_5[K_2->] + m leaves/hub with oriented back-arcs
// Mode 2: digon C_5[K_2<->] + m leaves/hub with oriented back-arcs on leaves
void test_c5_blowup(int mode, int m) {
    int n = 10 + 10 * m;
    Digraph D(n);
    vector<int> col(n);
    for (int i = 0; i < 5; i++) {
        col[i] = i;
        col[5 + i] = (i + 2) % 5;
        int ni = (i + 1) % 5;
        D.add_arc(i, ni);
        D.add_arc(i, 5 + ni);
        D.add_arc(5 + i, ni);
        D.add_arc(5 + i, 5 + ni);
        if (mode == 0 || mode == 2) {
            D.add_arc(i, 5 + i);
            D.add_arc(5 + i, i);
        } else {
            D.add_arc(i, 5 + i);
        }
    }
    int cur = 10;
    for (int h = 0; h < 10; h++) {
        int i = h % 5;
        bool is_v = (h >= 5);
        int lcol = is_v ? i : (i + 4) % 5;
        for (int k = 0; k < m; k++) {
            int z = cur++;
            col[z] = lcol;
            D.add_arc(h, z);
            if (mode == 0) {
                D.add_arc(z, h);
            } else {
                if (is_v) {
                    D.add_arc(z, (i + 4) % 5);
                } else {
                    D.add_arc(z, 5 + i);
                }
            }
        }
    }
    int thr = (n % 2 == 0) ? 1 : 0;
    cout << "Mode " << mode << " m=" << m << " n=" << n << " thr=" << thr
         << " sf=" << D.is_source_free() << " skf=" << D.is_sink_free()
         << " sc=" << D.is_strongly_connected() << " ori=" << D.is_oriented()
         << " 5col=" << D.is_proper_coloring(col, 5) << "\n";
    int min_d = 1e9, min_dp = 1e9, sum_d = 0;
    for (int c = 0; c < 5; c++) {
        vector<int> C;
        for (int v = 0; v < n; v++) if (col[v] == c) C.push_back(v);
        auto r = eval_safes0(D, C);
        min_d = min(min_d, r.delta);
        min_dp = min(min_dp, r.delta_plus);
        sum_d += r.delta;
        if (c == 0) {
            cout << "  C0: |I|=" << r.szI << " |N+|=" << r.szNp
                 << " |S0|=" << r.szS0 << " |S+|=" << r.szSp << " |T|=" << r.szT
                 << " safe=" << r.szSafe << " safe+=" << r.szSafePlus
                 << " delta=" << r.delta << " delta+=" << r.delta_plus << "\n";
        }
    }
    auto rh = eval_safes0(D, {0, 8});
    cout << "  ALL 5 C_c: min_delta=" << min_d << " min_delta+=" << min_dp
         << " sum_delta=" << sum_d << (min_dp > thr ? "  *** REFUTED ***" : "")
         << " | 2-hub subset {0,8}: delta=" << rh.delta << "\n";
}

int main() {
    for (int mode = 0; mode <= 2; mode++) {
        for (int m = 1; m <= 4; m++) {
            test_c5_blowup(mode, m);
        }
    }
    return 0;
}
