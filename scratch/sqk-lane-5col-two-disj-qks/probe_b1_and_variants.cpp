#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void rebuild_in() {
        in.assign(n, 0);
        for (int u = 0; u < n; ++u) {
            u64 m = out[u];
            while (m) { int v = __builtin_ctzll(m); m &= m - 1; in[v] |= (1ULL << u); }
        }
    }
    bool is_source_free(u64 sub) const {
        u64 m = sub;
        while (m) { int v = __builtin_ctzll(m); m &= m - 1; if ((in[v] & sub) == 0) return false; }
        return true;
    }
    u64 nplus(u64 S) const {
        u64 res = 0, m = S;
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; res |= out[u]; }
        return res;
    }
    bool is_indep(u64 S) const { return (nplus(S) & S) == 0; }
    bool is_qk(u64 Q) const {
        if (!is_indep(Q)) return false;
        u64 d1 = Q | nplus(Q);
        u64 d2 = d1 | nplus(d1);
        u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        return (d2 & all) == all;
    }
};

u64 bipartite_ok(const Digraph& D, u64 S, u64 C_a, u64 C_b) {
    u64 SA = S & C_a, SB = S & C_b, K = 0;
    while (true) {
        u64 UA = SA & ~D.nplus(SB);
        if (UA == 0) { K |= SB; break; }
        K |= UA;
        SA &= ~UA;
        SB &= ~D.nplus(UA);
    }
    return K;
}

u64 ok_shifted(const Digraph& D, u64 S, u64 A1, u64 Ca1, u64 Cb1, u64 X, u64 Ca2, u64 Cb2) {
    u64 KX = bipartite_ok(D, S & X, Ca2, Cb2);
    u64 K1 = bipartite_ok(D, (S & A1) & ~D.nplus(KX), Ca1, Cb1);
    return KX | K1;
}

struct Res {
    u64 Q1, Q2, R1, KU, KW, B1, Y0, R2, KY0, KB1, S_I;
    bool q2_ok;
};

Res run_thm1(const Digraph& D, u64 Ca1, u64 Cb1, u64 Ca2, u64 Cb2, u64 I) {
    u64 A1 = Ca1 | Cb1, A2 = Ca2 | Cb2, H = A1 | A2;
    u64 X = A2 & ~D.nplus(A1);
    u64 tA1 = A1 | X, tA2 = A2 & ~X;
    u64 U = tA1 & ~D.nplus(tA2);
    u64 R1 = I & ~D.nplus(U | tA2);
    u64 KU = ok_shifted(D, U & ~D.nplus(R1), A1, Ca1, Cb1, X, Ca2, Cb2);
    u64 KW = bipartite_ok(D, tA2 & ~(D.nplus(R1) | D.nplus(KU)), Ca2, Cb2);
    u64 Q1 = R1 | KU | KW;
    u64 B1 = tA1 & ~KU;
    u64 Y0 = tA2 & ~D.nplus(B1);
    u64 R2 = (I & ~R1) & ~D.nplus(Y0 | B1);
    u64 KY0 = bipartite_ok(D, Y0 & ~D.nplus(R2), Ca2, Cb2);
    u64 KB1 = ok_shifted(D, B1 & ~(D.nplus(R2) | D.nplus(KY0)), A1, Ca1, Cb1, X, Ca2, Cb2);
    u64 Q2 = R2 | KY0 | KB1;
    u64 S_I = H & ~D.nplus(H);
    return {Q1, Q2, R1, KU, KW, B1, Y0, R2, KY0, KB1, S_I, D.is_qk(Q2)};
}

bool test_B1(const Digraph& D, const Res& r, u64 Ca1, u64 Cb1, u64 Ca2, u64 Cb2, u64 I) {
    if (r.q2_ok) return true;
    u64 A1 = Ca1 | Cb1, A2 = Ca2 | Cb2;
    u64 X = A2 & ~D.nplus(A1);
    u64 d2 = r.Q2 | D.nplus(r.Q2) | D.nplus(D.nplus(r.Q2));
    u64 missed = (r.KU & r.S_I) & ~d2;
    u64 Rforce = 0, m = missed;
    while (m) {
        int s = __builtin_ctzll(m); m &= m - 1;
        u64 cand = D.in[s] & (I & ~r.R1);
        if (!cand) return false;
        Rforce |= (1ULL << __builtin_ctzll(cand));
    }
    u64 R2p = r.R2 | Rforce;
    u64 KY0p = bipartite_ok(D, r.Y0 & ~D.nplus(R2p), Ca2, Cb2);
    u64 KB1p = ok_shifted(D, r.B1 & ~(D.nplus(R2p) | D.nplus(KY0p)), A1, Ca1, Cb1, X, Ca2, Cb2);
    u64 R2new = r.R2 | (Rforce & ~D.nplus(KY0p | KB1p));
    u64 Q2p = R2new | KY0p | KB1p;
    return D.is_qk(Q2p) && ((Q2p & r.Q1) == 0);
}

// Exact check: does D - Q1 contain ANY QK of D? (backtracking for small n <= 20)
bool exists_disjoint_qk_rec(const Digraph& D, u64 allowed, u64 Q, u64 d2_target) {
    u64 d1 = Q | D.nplus(Q);
    u64 d2 = d1 | D.nplus(d1);
    u64 uncov = d2_target & ~d2;
    if (uncov == 0) return true;
    // Pick uncovered vertex with fewest covering candidates in allowed
    int best_v = -1; u64 best_cands = 0; int best_cnt = 1000;
    u64 m = uncov;
    while (m) {
        int v = __builtin_ctzll(m); m &= m - 1;
        // Candidates that 2-dominate v: v itself, N^-(v), N^-(N^-(v))
        u64 cands = (1ULL << v) | D.in[v];
        u64 in1 = D.in[v];
        while (in1) { int u = __builtin_ctzll(in1); in1 &= in1 - 1; cands |= D.in[u]; }
        cands &= allowed;
        int cnt = __builtin_popcountll(cands);
        if (cnt == 0) return false;
        if (cnt < best_cnt) { best_cnt = cnt; best_v = v; best_cands = cands; if (cnt == 1) break; }
    }
    u64 c = best_cands;
    while (c) {
        int u = __builtin_ctzll(c); c &= c - 1;
        u64 next_allowed = allowed & ~((1ULL << u) | D.out[u] | D.in[u]);
        if (exists_disjoint_qk_rec(D, next_allowed, Q | (1ULL << u), d2_target)) return true;
    }
    return false;
}

bool is_all_case2(const Digraph& D, const array<u64, 5>& C) {
    u64 all = (1ULL << D.n) - 1;
    for (int i = 0; i < 5; ++i) if (D.is_source_free(all & ~C[i])) return false;
    return true;
}

mt19937_64 rng(777);

Digraph make_init(int n, bool dig, array<u64, 5>& C) {
    C.fill(0);
    vector<int> col(n);
    for (int i = 0; i < 5; ++i) { col[i] = i; C[i] |= (1ULL << i); }
    for (int i = 5; i < n; ++i) { col[i] = rng() % 5; C[col[i]] |= (1ULL << i); }
    Digraph D(n);
    for (int i = 0; i < 5; ++i) D.add_arc(i, (i + 1) % 5);
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (u == v || col[u] == col[v]) continue;
            if (v < 5 && col[u] != (v + 4) % 5) continue;
            if (!dig && ((D.out[v] >> u) & 1)) continue;
            if ((rng() % 100) < 35) D.add_arc(u, v);
        }
    }
    for (int v = 5; v < n; ++v) {
        if (D.in[v] == 0) {
            int u = rng() % n;
            while (col[u] == col[v] || (!dig && ((D.out[v] >> u) & 1))) u = rng() % n;
            D.add_arc(u, v);
        }
    }
    D.rebuild_in();
    return D;
}

int main() {
    // 1. Test if D - Q1* ALWAYS has a QK of D on Case-2 5-col single choices (when B1 fails!)
    int b1_fails_checked = 0, no_disj_from_Q1 = 0;
    for (int trial = 0; trial < 50000 && b1_fails_checked < 500; ++trial) {
        int n = 7 + (rng() % 9); // 7..15
        bool dig = (rng() & 1);
        array<u64, 5> C;
        Digraph D = make_init(n, dig, C);
        if (!D.is_source_free((1ULL << n) - 1)) continue;
        auto r = run_thm1(D, C[0], C[1], C[2], C[3], C[4]);
        if (!r.q2_ok && !test_B1(D, r, C[0], C[1], C[2], C[3], C[4])) {
            b1_fails_checked++;
            u64 all = (1ULL << n) - 1;
            if (!exists_disjoint_qk_rec(D, all & ~r.Q1, 0, all)) {
                no_disj_from_Q1++;
                if (no_disj_from_Q1 == 1) {
                    cout << "FOUND Case-2 5-col where D - Q1* has NO QK of D! n=" << n << " dig=" << dig << "\n";
                }
            }
        }
    }
    cout << "Checked " << b1_fails_checked << " B1-failing single choices: no_disj_from_Q1=" << no_disj_from_Q1 << "\n";

    // 2. SA minimizing B1 count out of 30 on All-Case-2 5-colorable digraphs
    int best_b1 = 31;
    long long evals = 0;
    for (int restart = 0; restart < 120; ++restart) {
        int n = 10 + (restart % 11); // 10..20
        bool dig = (restart & 1);
        array<u64, 5> C;
        Digraph D = make_init(n, dig, C);
        if (!D.is_source_free((1ULL << n) - 1) || !is_all_case2(D, C)) continue;
        vector<int> col(n);
        for (int c = 0; c < 5; ++c) for (int v = 0; v < n; ++v) if (C[c] & (1ULL << v)) col[v] = c;
        auto eval_b1 = [&](const Digraph& G) {
            int cnt = 0;
            for (int i = 0; i < 5; ++i) {
                int rem[4], idx = 0;
                for (int j = 0; j < 5; ++j) if (j != i) rem[idx++] = j;
                int pairs[6][4] = {
                    {rem[0], rem[1], rem[2], rem[3]}, {rem[2], rem[3], rem[0], rem[1]},
                    {rem[0], rem[2], rem[1], rem[3]}, {rem[1], rem[3], rem[0], rem[2]},
                    {rem[0], rem[3], rem[1], rem[2]}, {rem[1], rem[2], rem[0], rem[3]}
                };
                for (int p = 0; p < 6; ++p) {
                    auto r = run_thm1(G, C[pairs[p][0]], C[pairs[p][1]], C[pairs[p][2]], C[pairs[p][3]], C[i]);
                    if (test_B1(G, r, C[pairs[p][0]], C[pairs[p][1]], C[pairs[p][2]], C[pairs[p][3]], C[i])) cnt++;
                }
            }
            return cnt;
        };
        int cur = eval_b1(D);
        evals++;
        best_b1 = min(best_b1, cur);
        double T = 2.0;
        for (int step = 0; step < 800; ++step) {
            T *= 0.994;
            int u = rng() % n, v = rng() % n;
            if (u == v || col[u] == col[v]) continue;
            Digraph D2 = D;
            bool has_uv = (D2.out[u] >> v) & 1;
            if (has_uv) { D2.out[u] &= ~(1ULL << v); D2.in[v] &= ~(1ULL << u); }
            else {
                D2.out[u] |= (1ULL << v); D2.in[v] |= (1ULL << u);
                if (!dig) { D2.out[v] &= ~(1ULL << u); D2.in[u] &= ~(1ULL << v); }
            }
            if (!D2.is_source_free((1ULL << n) - 1) || !is_all_case2(D2, C)) continue;
            int nxt = eval_b1(D2);
            evals++;
            if (nxt < best_b1) best_b1 = nxt;
            int delta = nxt - cur;
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / T)) {
                D = D2; cur = nxt;
            }
        }
    }
    cout << "SA minimizing B1 (" << evals << " evals): best_b1=" << best_b1 << "/30\n";
    return 0;
}
