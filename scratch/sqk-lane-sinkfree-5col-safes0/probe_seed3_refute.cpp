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
};

struct EvalRes { int delta, delta_plus, szI, szNp, szS0, szSp, szT, szSafe; };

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
    vector<int> inT(n, 0); int szT = 0;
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
            for (int u : I_vec) if (Isafe[u]) for (int x : D.out[u]) dom1[x] = 1;
            if (incSp) for (int s : Sp) for (int x : D.out[s]) dom1[x] = 1;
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

void test_hub0_seed3(int M, int m) {
    int n = 7 + M + 6 * m;
    Digraph D(n);
    int qr[7] = {0, 1, 1, 0, 1, 0, 0};
    for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++)
            if (i != j && qr[(j - i + 7) % 7]) D.add_arc(i, j);
    int cur = 7;
    for (int k = 0; k < M; k++) { int z = cur++; D.add_arc(0, z); D.add_arc(z, 1); }
    for (int i = 1; i < 7; i++)
        for (int k = 0; k < m; k++) { int z = cur++; D.add_arc(i, z); D.add_arc(z, 0); }

    int thr = (n % 2 == 0) ? 1 : 0;
    // In any Hall-out IS, since all leaves of 0 point ONLY to 1, at most 1 leaf of 0 can be in I.
    // Since all leaves of 1..6 point ONLY to 0, at most 1 leaf from L_1 U ... U L_6 can be in I!
    // Thus EVERY Hall-out IS is accounted for by h in {-1..6}, b0 in {0,1}, and b16 in {-1, 1..6}!
    int best_hcov = -1e9, min_d_hcov = 1e9, cnt_hcov = 0;
    int best_all_d = 1e9;
    for (int h = -1; h < 7; h++) {
        for (int b0 = 0; b0 <= 1; b0++) {
            for (int b16 = 0; b16 <= 6; b16++) { // 0 means none, 1..6 means 1 leaf of hub b16
                if (h == -1 && b0 == 0 && b16 == 0) continue;
                if (h != -1) {
                    if (b0 && (h == 0 || h == 1)) continue;
                    if (b16 && (h == b16 || h == 0)) continue;
                }
                vector<int> I;
                if (h != -1) I.push_back(h);
                if (b0) I.push_back(7);
                if (b16) I.push_back(7 + M + (b16 - 1) * m);
                auto r = eval_safes0(D, I);
                best_all_d = min(best_all_d, r.delta);
                int cov = r.szNp + r.szI;
                if (cov > best_hcov) { best_hcov = cov; min_d_hcov = r.delta_plus; cnt_hcov = 1; }
                else if (cov == best_hcov) { min_d_hcov = min(min_d_hcov, r.delta_plus); cnt_hcov++; }
            }
        }
    }
    cout << "Hub0-Trap(M=" << M << ", m=" << m << ") n=" << n << " thr=" << thr
         << " | Seed3(Hall-out): cov=" << best_hcov << " cnt=" << cnt_hcov
         << " min_d+=" << min_d_hcov << (min_d_hcov > thr ? " *** SEED3 REFUTED ***" : "")
         << " | best_all_d=" << best_all_d << "\n";
}

int main() {
    for (int m = 5; m <= 7; m++) {
        for (int M = m + 7; M <= m + 9; M++) {
            test_hub0_seed3(M, m);
        }
    }
    return 0;
}
