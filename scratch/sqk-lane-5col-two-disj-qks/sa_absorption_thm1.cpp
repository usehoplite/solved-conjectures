#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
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
        K |= UA; SA &= ~UA; SB &= ~D.nplus(UA);
    }
    return K;
}

// OK for A_base u Zin u Zout where A_base = Ca u Cb is bipartite, Zin u Zout <= I is indep,
// no arcs A_base -> Zin, no arcs Zout -> A_base.
u64 ok_abs(const Digraph& D, u64 S, u64 Ca, u64 Cb, u64 Zin, u64 Zout) {
    u64 Kin = S & Zin;
    u64 Kbase = bipartite_ok(D, (S & (Ca | Cb)) & ~D.nplus(Kin), Ca, Cb);
    u64 Kout = (S & Zout) & ~D.nplus(Kbase);
    return Kin | Kbase | Kout;
}

// OK for tA1 = A1_star u X where no arcs A1_star -> X
u64 ok_shifted_abs(const Digraph& D, u64 S,
                   u64 Ca1, u64 Cb1, u64 Z1in, u64 Z1out,
                   u64 X, u64 Ca2, u64 Cb2, u64 Z2in, u64 Z2out) {
    u64 A1s = Ca1 | Cb1 | Z1in | Z1out;
    u64 KX = ok_abs(D, S & X, Ca2, Cb2, Z2in, Z2out);
    u64 K1 = ok_abs(D, (S & A1s) & ~D.nplus(KX), Ca1, Cb1, Z1in, Z1out);
    return KX | K1;
}

bool run_abs_thm1(const Digraph& D, u64 Ca1, u64 Cb1, u64 Ca2, u64 Cb2, u64 I, bool* became_case1 = nullptr) {
    u64 A1 = Ca1 | Cb1, A2 = Ca2 | Cb2;
    u64 Z1in = 0, Z1out = 0, Z2in = 0, Z2out = 0, Irem = 0;
    u64 m = I;
    while (m) {
        int r = __builtin_ctzll(m); m &= m - 1;
        u64 bit = 1ULL << r;
        if ((D.in[r] & A1) == 0) Z1in |= bit;
        else if ((D.out[r] & A1) == 0) Z1out |= bit;
        else if ((D.in[r] & A2) == 0) Z2in |= bit;
        else if ((D.out[r] & A2) == 0) Z2out |= bit;
        else Irem |= bit;
    }
    u64 A1s = A1 | Z1in | Z1out;
    u64 A2s = A2 | Z2in | Z2out;
    u64 H = A1s | A2s;
    if (became_case1) *became_case1 = D.is_source_free(H);

    u64 X = A2s & ~D.nplus(A1s);
    u64 tA1 = A1s | X, tA2 = A2s & ~X;
    u64 U = tA1 & ~D.nplus(tA2);
    u64 R1 = Irem & ~D.nplus(U | tA2);
    u64 KU = ok_shifted_abs(D, U & ~D.nplus(R1), Ca1, Cb1, Z1in, Z1out, X, Ca2, Cb2, Z2in, Z2out);
    u64 KW = ok_abs(D, tA2 & ~(D.nplus(R1) | D.nplus(KU)), Ca2, Cb2, Z2in, Z2out);
    u64 Q1 = R1 | KU | KW;

    u64 B1 = tA1 & ~KU;
    u64 Y0 = tA2 & ~D.nplus(B1);
    u64 R2 = (Irem & ~R1) & ~D.nplus(Y0 | B1);
    u64 KY0 = ok_abs(D, Y0 & ~D.nplus(R2), Ca2, Cb2, Z2in, Z2out);
    u64 KB1 = ok_shifted_abs(D, B1 & ~(D.nplus(R2) | D.nplus(KY0)), Ca1, Cb1, Z1in, Z1out, X, Ca2, Cb2, Z2in, Z2out);
    u64 Q2 = R2 | KY0 | KB1;

    assert(D.is_qk(Q1) && ((Q1 & Q2) == 0));
    return D.is_qk(Q2);
}

int count_abs_30(const Digraph& D, const array<u64, 5>& C, int* c1_cnt = nullptr) {
    int ok = 0, c1 = 0;
    for (int i = 0; i < 5; ++i) {
        int rem[4], idx = 0;
        for (int j = 0; j < 5; ++j) if (j != i) rem[idx++] = j;
        int pairs[6][4] = {
            {rem[0], rem[1], rem[2], rem[3]}, {rem[2], rem[3], rem[0], rem[1]},
            {rem[0], rem[2], rem[1], rem[3]}, {rem[1], rem[3], rem[0], rem[2]},
            {rem[0], rem[3], rem[1], rem[2]}, {rem[1], rem[2], rem[0], rem[3]}
        };
        for (int p = 0; p < 6; ++p) {
            bool bc1 = false;
            if (run_abs_thm1(D, C[pairs[p][0]], C[pairs[p][1]], C[pairs[p][2]], C[pairs[p][3]], C[i], &bc1)) ok++;
            if (bc1) c1++;
        }
    }
    if (c1_cnt) *c1_cnt = c1;
    return ok;
}

bool is_all_case2(const Digraph& D, const array<u64, 5>& C) {
    u64 all = (1ULL << D.n) - 1;
    for (int i = 0; i < 5; ++i) if (D.is_source_free(all & ~C[i])) return false;
    return true;
}

mt19937_64 rng(54321);

Digraph make_init(int n, bool dig, array<u64, 5>& C) {
    C.fill(0);
    vector<int> col(n);
    for (int i = 0; i < 5; ++i) { col[i] = i; C[i] |= (1ULL << i); }
    for (int i = 5; i < n; ++i) { col[i] = rng() % 5; C[col[i]] |= (1ULL << i); }
    Digraph D(n);
    for (int i = 0; i < 5; ++i) D.add_arc(i, (i + 1) % 5);
    for (int u = 0; u < n; ++u) for (int v = 0; v < n; ++v) {
        if (u == v || col[u] == col[v]) continue;
        if (v < 5 && col[u] != (v + 4) % 5) continue;
        if (!dig && ((D.out[v] >> u) & 1)) continue;
        if ((rng() % 100) < 40) D.add_arc(u, v);
    }
    for (int v = 5; v < n; ++v) if (D.in[v] == 0) {
        int u = rng() % n;
        while (col[u] == col[v] || (!dig && ((D.out[v] >> u) & 1))) u = rng() % n;
        D.add_arc(u, v);
    }
    D.rebuild_in();
    return D;
}

int main() {
    int best_abs = 31, best_c1 = 31;
    long long evals = 0;
    for (int restart = 0; restart < 150; ++restart) {
        int n = 10 + (restart % 15); // 10..24
        bool dig = (restart & 1);
        array<u64, 5> C;
        Digraph D = make_init(n, dig, C);
        if (!D.is_source_free((1ULL << n) - 1) || !is_all_case2(D, C)) continue;
        vector<int> col(n);
        for (int c = 0; c < 5; ++c) for (int v = 0; v < n; ++v) if (C[c] & (1ULL << v)) col[v] = c;
        int c1 = 0;
        int cur = count_abs_30(D, C, &c1);
        evals++;
        best_abs = min(best_abs, cur);
        best_c1 = min(best_c1, c1);
        double T = 2.5;
        for (int step = 0; step < 1000; ++step) {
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
            int nc1 = 0;
            int nxt = count_abs_30(D2, C, &nc1);
            evals++;
            best_abs = min(best_abs, nxt);
            best_c1 = min(best_c1, nc1);
            int delta = nxt - cur;
            if (delta <= 0 || uniform_real_distribution<double>(0, 1)(rng) < exp(-delta / T)) {
                D = D2; cur = nxt;
            }
        }
    }
    cout << "SA Absorption+Thm1' (" << evals << " evals): best_abs=" << best_abs << "/30, best_became_case1=" << best_c1 << "/30\n";
    return 0;
}
