#include <bits/stdc++.h>
using namespace std;

// Test a NEW generalization of Lane 121 Theorem 2 for co-bipartite digraphs D = K1 u K2!
// Wait: in Lane 121 Theorem 2, we needed:
//   For every u in K1*, D*[M(u)] has a dominating vertex (so Q_u = {u, x*} covers N+[u] u M(u) at 1).
// Question 1: Does Theorem 2 STILL hold if instead of "hereditarily dominated M(u)", we ONLY assume:
//   "In the B-covered-irreducible core D*, for every u in K1*, D*[M(u)] has a dominating vertex"?
//   YES! That's literally the proof of Theorem 2!
// Question 2: What if K1* has SOME vertices u with NO dominating vertex in M(u) (e.g. M(u) = C_3),
//   BUT every u in K1* has AT LEAST ONE QK {u, x} (i.e. M_QK(u) != empty)?
//   Let's test if picking ONE QK Q_u = {u, x_u} (or best distribution mu_u) for each u in K1* u K_glob
//   with ACTUAL coverage C[u, y] = Pr[y in N+[Q]] has LP >= 1/2!
// Question 3: What about "One-Sided Dominating-M OR King" — wait, if u in K1* is a KING of D* (B(u)=empty),
//   we DON'T need M(u) to have a dominating vertex!!
//   WAIT A SECOND!! CHECK THAT!!
//   If u in K1* is a KING of D*, its QK is {u} (which covers N+[u] at 1, M(u) at 0 — wait, for C[u,v]+C[v,u]>=1
//   on U = K1* u K_glob, if u in K1* and v in K_glob are non-adjacent, then {u, v} IS A QK (since u is a king!),
//   and for mu_u on { {u, x} : x in M(u) }, mu_u covers M(u) at >= 1/2!
//   Does the blocker-domination step for z in K2* \ K_glob STILL work if u in K1* is a king of D*?!
//   CHECK! If u in K1* is a king, and z in K2* \ K_glob, and b in B(z):
//   Suppose b in K2*. If u -> b and z in M(u), then {u, x} covers b at 1 and z at >= 1/2 (NOT 1!).
//   So C[u, z] could be 1/2 while C[u, b] = 1!
//   LET'S TEST THIS NUMERICALLY RIGHT NOW!

double solve_game_lp(const vector<vector<double>>& A) {
    int n = (int)A.size(), m = (int)A[0].size();
    if (m == 0) return 0.0;
    int R = m, C = n + m;
    vector<vector<double>> T(R + 1, vector<double>(C + 1, 0.0));
    for (int j = 0; j < m; ++j) {
        for (int i = 0; i < n; ++i) T[j][i] = A[i][j] + 1.0;
        T[j][n + j] = 1.0; T[j][C] = 1.0;
    }
    for (int i = 0; i < n; ++i) T[R][i] = -1.0;
    vector<int> basis(R);
    for (int j = 0; j < R; ++j) basis[j] = n + j;
    for (int iter = 0; iter < 800; ++iter) {
        int col = -1; double best = -1e-11;
        for (int c = 0; c < C; ++c) if (T[R][c] < best) { best = T[R][c]; col = c; }
        if (col == -1) break;
        int row = -1; double min_rat = 1e30;
        for (int r = 0; r < R; ++r) if (T[r][col] > 1e-11) {
            double rat = T[r][C] / T[r][col];
            if (rat < min_rat - 1e-12 || (fabs(rat - min_rat) <= 1e-12 && basis[r] < basis[row])) {
                min_rat = rat; row = r;
            }
        }
        if (row == -1) break;
        basis[row] = col;
        double piv = T[row][col];
        for (int c = 0; c <= C; ++c) T[row][c] /= piv;
        for (int r = 0; r <= R; ++r) if (r != row && fabs(T[r][col]) > 1e-14) {
            double f = T[r][col];
            for (int c = 0; c <= C; ++c) T[r][c] -= f * T[row][c];
        }
    }
    double opt = T[R][C];
    return (opt > 1e-12) ? (1.0 / opt - 1.0) : 0.0;
}

// Test on general co-bipartite digraphs:
// (A) What is min LP value when we restrict to QKs of the form:
//     - all kings {k} (k in K1 u K2), PLUS
//     - all pair QKs {u, v} (u in K1, v in K2)? (This is ALL QKs of D!)
// (B) What if we restrict to QKs that contain at least one vertex of S_ok(D)?
//     i.e., Q_Sok(D) = { Q in Q(D) : Q cap S_ok(D) != empty }!
//     (Note: in G13_irred, {0, 8} has 8 in S_ok(D)!! So {0, 8} IS in Q_Sok(D)!!)
// (C) What if we restrict to QKs {u, v} where u is a king of D[K1] OR v is a king of D[K2] OR {k} is a king of D?
//     Wait: Lane 121 refuted "QKs hitting Kings(K1) u Kings(K2)" (13/6000 fails).
//     What about "QKs hitting S_ok(D)"?!
int main() {
    mt19937 rng(42);
    uniform_real_distribution<double> U(0, 1);
    cout << "=== Probing Q_Sok(D) = {Q in Q(D) : Q cap S_ok(D) != empty} on alpha<=2 ===" << endl;
    // Wait: for alpha<=2, ANY QK Q has |Q| <= 2!
    // If Q = {u} is a singleton QK, then u is a king => u in S_ok(D)!
    // So the ONLY QK NOT in Q_Sok(D) is a pair {u, v} where BOTH u not in S_ok(D) AND v not in S_ok(D)!
    // Let's check if Q_Sok(D) ALWAYS has Plain WLQK LP >= 1/2!
    for (int n : {8, 9, 10, 11, 12}) {
        double min_qsok = 1e9;
        int fails = 0, tested = 0, had_both_nonsok_qk = 0;
        for (int t = 0; t < 1500; ++t) {
            int n1 = n / 2, n2 = n - n1;
            uint32_t out[16] = {}, in[16] = {}, na[16] = {};
            uint32_t full = (1u << n) - 1;
            for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
                bool cross = (i < n1) != (j < n1);
                if (cross && U(rng) < 0.45) continue; // non-edge
                if (U(rng) < 0.5) { out[i] |= (1u<<j); in[j] |= (1u<<i); }
                else { out[j] |= (1u<<i); in[i] |= (1u<<j); }
            }
            for (int i = 0; i < n; ++i) na[i] = full & ~(out[i] | in[i] | (1u<<i));
            // Compute B(u) and S_ok(u)
            uint32_t B[16];
            bool sok[16];
            for (int u = 0; u < n; ++u) {
                uint32_t n1u = (1u<<u)|out[u], n2u = n1u;
                for (int x = 0; x < n; ++x) if ((n1u>>x)&1) n2u |= out[x];
                B[u] = full & ~n2u;
            }
            for (int u = 0; u < n; ++u) {
                if (B[u] == 0) { sok[u] = true; continue; }
                vector<int> mv, mqk;
                for (int x = 0; x < n; ++x) if ((na[u]>>x)&1) {
                    mv.push_back(x);
                    if ((B[u] & B[x]) == 0) mqk.push_back(x);
                }
                if (mqk.empty()) { sok[u] = false; continue; }
                vector<vector<double>> A(mv.size(), vector<double>(mqk.size(), 0.0));
                for (int i = 0; i < (int)mv.size(); ++i)
                    for (int j = 0; j < (int)mqk.size(); ++j)
                        if (mqk[j] == mv[i] || ((out[mqk[j]]>>mv[i])&1)) A[i][j] = 1.0;
                sok[u] = (solve_game_lp(A) >= 0.5 - 1e-9);
            }
            // Collect QKs hitting S_ok
            vector<uint32_t> qsok;
            bool has_excl = false;
            for (int u = 0; u < n; ++u) {
                if (B[u] == 0) qsok.push_back(1u << u);
                for (int v = u+1; v < n; ++v) {
                    if (((na[u]>>v)&1) && ((B[u] & B[v]) == 0)) {
                        if (sok[u] || sok[v]) qsok.push_back((1u<<u)|(1u<<v));
                        else has_excl = true;
                    }
                }
            }
            if (has_excl) had_both_nonsok_qk++;
            tested++;
            vector<vector<double>> A(n, vector<double>(qsok.size(), 0.0));
            for (int j = 0; j < (int)qsok.size(); ++j) {
                uint32_t cov = qsok[j];
                for (int i = 0; i < n; ++i) if ((qsok[j]>>i)&1) cov |= out[i];
                for (int i = 0; i < n; ++i) if ((cov>>i)&1) A[i][j] = 1.0;
            }
            double lp = solve_game_lp(A);
            min_qsok = min(min_qsok, lp);
            if (lp < 0.5 - 1e-6) fails++;
        }
        cout << "n=" << n << " tested=" << tested << " had_both_nonsok_qk=" << had_both_nonsok_qk
             << " fails=" << fails << " min_QSok_LP=" << fixed << setprecision(6) << min_qsok << endl;
    }
    return 0;
}
