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

// Test our idea to BREAK Seed 1-max on a sink-free SC digraph!
// Take P_7 (0..6), each hub i has m leaves L_i.
// Suppose hub 0 has M extra leaves (M >> m), so ANY maximizer of |N^+(I)| - |I| MUST contain hub 0!
// And EVERY leaf of hubs {1,2,4} (N^+(0)) points ONLY to hub 0 (so they are in S_0({0}), NOT S_+, AND they CANNOT be added to {0} because they have an arc -> 0!!)!
// And EVERY leaf of hubs {3,5,6} (N^-(0)) points ONLY to hub 0 (so they ALSO CANNOT be added to {0}!!)!
// WAIT A SECOND!!
// CHECK WHAT HAPPENS TO {0} IN THAT GRAPH!!
// - All leaves of 0 point to 1 (oriented!).
// - All leaves of 1,2,4,3,5,6 point to 0!
// Let's test!
void test_hub0_trap(int M, int m) {
    int n = 7 + M + 6 * m;
    Digraph D(n);
    int qr[7] = {0, 1, 1, 0, 1, 0, 0};
    for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++)
            if (i != j && qr[(j - i + 7) % 7]) D.add_arc(i, j);
    int cur = 7;
    for (int k = 0; k < M; k++) {
        int z = cur++;
        D.add_arc(0, z);
        D.add_arc(z, 1); // oriented (0->1->... and 0->z->1)
    }
    for (int i = 1; i < 7; i++) {
        for (int k = 0; k < m; k++) {
            int z = cur++;
            D.add_arc(i, z);
            D.add_arc(z, 0); // points to 0!
        }
    }
    // Evaluate I = {0}:
    // N+(0) = {1,2,4} U L_0 (size 3 + M).
    // R_{0} = {3,5,6} U L_{1,2,4} U L_{3,5,6}.
    // Every vertex in R_{0} has an arc -> 0!! So {0} is MAXIMAL IS AND STRICT UNIQUE MAXIMIZER of |N^+(I)| - |I| (for M > 3m)!!
    // Wait: what is Delta({0})?!
    // L_{1,2,4} (3m leaves) are in S_0({0}) (their ONLY in-neighbor is in {1,2,4} <= N+(0), and their ONLY out-neighbor is 0 in I!).
    // Is 0 safe? NO! {3,5,6} <= Y'_{0} have arcs -> 0!
    // So S_0^{safe}({0}) = empty!
    // Thus Delta({0}) = 1 - (3 + M) + 3m = 3m - M - 2!!
    // Wait: we need M > m so {0} beats {1} (surplus of {1} is 3 + m - 1 = m + 2; surplus of {0} is M + 2; surplus of {1, z in L_0}? No, z in L_0 -> 1 so {1} can't add L_0!).
    // Even better: what is the surplus of ANY IS NOT containing 0?
    // If I contains hub i != 0 (plus at most 1 leaf from L_0? No, L_0 -> 1, so if i != 1 we can add 1 leaf from L_0 hitting 1, +0 surplus):
    // Max surplus without 0 is at most (3 + m) - 1 + 1 = m + 3!
    // So we ONLY need M > m + 1 (say M = m + 2) for {0} to be the STRICT UNIQUE MAXIMIZER of |N^+(I)| - |I|!!
    // AND THEN Delta({0}) = 3m - (m + 2) - 2 = 2m - 4!!
    // AT m = 3, M = 5: n = 7 + 5 + 18 = 30 (even, thr=1), Delta({0}) = 2*3 - 4 = +2 > 1!!
    // AT m = 4, M = 6: n = 7 + 6 + 24 = 37 (odd, thr=0), Delta({0}) = 2*4 - 4 = +4 > 0!!
    auto r0 = eval_safes0(D, {0});
    int thr = (n % 2 == 0) ? 1 : 0;
    // Check max surplus over ALL ISs? Since leaves of i are twins, any max-surplus IS takes <= 1 leaf per hub!
    // Let's verify exact max surplus over all c_i in {0, 1}!
    int best_surp = -1e9, best_szI = -1e9;
    vector<int> best_I;
    int count_best = 0;
    int min_d_at_best = 1e9;
    for (int h = -1; h < 7; h++) {
        for (int mask = 0; mask < 128; mask++) {
            if (h == -1 && mask == 0) continue;
            // Check independence
            bool ok = true;
            if (h != -1) {
                if ((mask >> h) & 1) ok = false;
                // leaf of 0 -> 1, leaf of i>=1 -> 0
                if (h == 1 && (mask & 1)) ok = false;
                if (h == 0 && (mask & ~1)) ok = false;
            }
            if (!ok) continue;
            vector<int> I;
            if (h != -1) I.push_back(h);
            int pos = 7;
            for (int i = 0; i < 7; i++) {
                if ((mask >> i) & 1) I.push_back(pos);
                pos += (i == 0 ? M : m);
            }
            auto r = eval_safes0(D, I);
            int surp = r.szNp - r.szI;
            if (surp > best_surp || (surp == best_surp && r.szI > best_szI)) {
                best_surp = surp; best_szI = r.szI; best_I = I; count_best = 1; min_d_at_best = r.delta;
            } else if (surp == best_surp && r.szI == best_szI) {
                count_best++; min_d_at_best = min(min_d_at_best, r.delta);
            }
        }
    }
    // Also check Hall-out max coverage (Seed 3)!
    int best_hcov = -1e9, min_d_hcov = 1e9;
    vector<int> best_hI;
    for (int h = -1; h < 7; h++) {
        for (int mask = 0; mask < 128; mask++) {
            if (h == -1 && mask == 0) continue;
            bool ok = true;
            if (h != -1) {
                if ((mask >> h) & 1) ok = false;
                if (h == 1 && (mask & 1)) ok = false;
                if (h == 0 && (mask & ~1)) ok = false;
            }
            if (!ok) continue;
            // Hall-out check: leaves of 1..6 ALL point ONLY to 0! So at most ONE leaf from {1..6} can be in a Hall-out IS!
            int cnt16 = __builtin_popcount(mask & ~1);
            if (cnt16 > 1) continue;
            // If h != -1 and h's out-neighbors cover 0 (i.e. h in {3,5,6}), wait: h has out-deg 3+m >= 2, so {h, leaf} has N+ >= 3+m >= 2 -> Hall-out!
            vector<int> I;
            if (h != -1) I.push_back(h);
            int pos = 7;
            for (int i = 0; i < 7; i++) {
                if ((mask >> i) & 1) I.push_back(pos);
                pos += (i == 0 ? M : m);
            }
            auto r = eval_safes0(D, I);
            int cov = r.szNp + r.szI;
            if (cov > best_hcov) { best_hcov = cov; min_d_hcov = r.delta; best_hI = I; }
            else if (cov == best_hcov) min_d_hcov = min(min_d_hcov, r.delta);
        }
    }
    cout << "Hub0-Trap(M=" << M << ", m=" << m << ") n=" << n << " thr=" << thr
         << " | delta({0})=" << r0.delta << " (S0=" << r0.szS0 << " safe=" << r0.szSafe << ")"
         << " | Seed1-max: surp=" << best_surp << " |I|=" << best_szI << " cnt=" << count_best
         << " delta=" << min_d_at_best << (min_d_at_best > thr ? " *** SEED1-MAX REFUTED ***" : "")
         << " | Seed3(Hall-out): cov=" << best_hcov << " delta=" << min_d_hcov
         << (min_d_hcov > thr ? " *** SEED3 REFUTED ***" : "") << "\n";
}

int main() {
    for (int m = 2; m <= 5; m++) {
        test_hub0_trap(m + 2, m);
        test_hub0_trap(m + 3, m);
    }
    return 0;
}
