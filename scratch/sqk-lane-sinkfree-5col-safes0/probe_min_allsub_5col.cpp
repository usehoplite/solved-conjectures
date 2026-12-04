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

int eval_dp(const Digraph& D, const vector<int>& I_vec) {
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
        for (int s : Sp) for (int x : D.out[s]) dom1[x] = 1;
        bool ch = false;
        for (int s : S0) {
            if (!inA[s]) continue;
            bool ok = false;
            for (int x : D.in[s]) if (dom1[x]) { ok = true; break; }
            if (!ok) { inA[s] = 0; ch = true; }
        }
        if (!ch) break;
    }
    int safe_p = 0;
    for (int s : S0) if (inA[s]) safe_p++;
    return (int)I_vec.size() - szNp + (int)S0.size() + (int)Sp.size() - szT - 2 * safe_p;
}

int main() {
    // 1. Digon C_5[K_2<->] + oriented leaves (mu, mv) for even n <= 70
    cout << "=== Digon C_5[K_2<->] + oriented leaves (even n) ===\n";
    for (int mu = 2; mu <= 5; mu++) {
        for (int mv = 4; mv <= 7; mv++) {
            int n = 10 + 5 * mu + 5 * mv;
            if (n % 2 != 0 || n > 70) continue;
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
                for (int k = 0; k < mu; k++) { int z = cur++; col[z] = (i + 4) % 5; D.add_arc(i, z); D.add_arc(z, 5 + i); if (col[z] == 0) c0_u1.push_back(z); }
                for (int k = 0; k < mv; k++) { int z = cur++; col[z] = i; D.add_arc(5 + i, z); D.add_arc(z, (i + 1) % 5); if (col[z] == 0) c0_v0.push_back(z); }
            }
            int best = 1e9;
            for (int hm = 0; hm < 4; hm++)
                for (int a = 0; a <= mu; a++)
                    for (int b = 0; b <= mv; b++) {
                        if (hm == 0 && a == 0 && b == 0) continue;
                        vector<int> I;
                        if (hm & 1) I.push_back(0);
                        if (hm & 2) I.push_back(8);
                        for (int k = 0; k < a; k++) I.push_back(c0_u1[k]);
                        for (int k = 0; k < b; k++) I.push_back(c0_v0[k]);
                        best = min(best, eval_dp(D, I));
                    }
            if (best > 1) cout << "  mu=" << mu << " mv=" << mv << " n=" << n << " thr=1 best_sub_d+=" << best << " *** REFUTED ***\n";
        }
    }
    // 2. Oriented C_5[C_4] + (mu, mv) for n <= 130
    cout << "=== Oriented C_5[C_4] + (mu, mv) ===\n";
    for (int mu = 2; mu <= 6; mu++) {
        for (int mv = 4; mv <= 7; mv++) {
            int nhubs = 20, n = nhubs + 10 * mu + 10 * mv;
            if (n > 130) continue;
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
            for (int i = 0; i < 5; i++)
                for (int a = 0; a < 2; a++) {
                    for (int k = 0; k < mu; k++) { int z = cur++; col[z] = (i + 4) % 5; D.add_arc(uid(i, a), z); D.add_arc(z, vid(i, 0)); if (col[z] == 0) c0_g[2 + a].push_back(z); }
                    for (int k = 0; k < mv; k++) { int z = cur++; col[z] = i; D.add_arc(vid(i, a), z); D.add_arc(z, uid((i + 1) % 5, 0)); if (col[z] == 0) c0_g[a].push_back(z); }
                }
            int hubs[4] = {uid(0,0), uid(0,1), vid(3,0), vid(3,1)};
            int best = 1e9;
            // Check all (0, 1, m) first, then full if > 1
            for (int hm = 0; hm < 16; hm++)
                for (int a0 : {0, 1, mv})
                for (int a1 : {0, 1, mv})
                for (int b0 : {0, 1, mu})
                for (int b1 : {0, 1, mu}) {
                    if (hm == 0 && a0 == 0 && a1 == 0 && b0 == 0 && b1 == 0) continue;
                    vector<int> I;
                    for (int bit = 0; bit < 4; bit++) if ((hm >> bit) & 1) I.push_back(hubs[bit]);
                    for (int k = 0; k < a0; k++) I.push_back(c0_g[0][k]);
                    for (int k = 0; k < a1; k++) I.push_back(c0_g[1][k]);
                    for (int k = 0; k < b0; k++) I.push_back(c0_g[2][k]);
                    for (int k = 0; k < b1; k++) I.push_back(c0_g[3][k]);
                    best = min(best, eval_dp(D, I));
                }
            if (best > 1) cout << "  Oriented C5[C4] mu=" << mu << " mv=" << mv << " n=" << n << " thr=1 best_sub_d+(0,1,m)=" << best << " *** CANDIDATE ***\n";
        }
    }
    return 0;
}
