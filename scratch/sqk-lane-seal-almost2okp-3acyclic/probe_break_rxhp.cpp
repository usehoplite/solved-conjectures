#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64], in[64];
    u64 A1, A2;
    Digraph(int n_=0) : n(n_), A1(0), A2(0) {
        memset(out, 0, sizeof(out));
        memset(in, 0, sizeof(in));
    }
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
    u64 Np(u64 S) const {
        u64 r = 0;
        while (S) { int u = __builtin_ctzll(S); S &= S - 1; r |= out[u]; }
        return r;
    }
    bool is_indep(u64 Q) const {
        u64 t = Q;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if (out[u] & Q) return false; }
        return true;
    }
    u64 reach2(u64 Q, u64 V) const {
        u64 r1 = (Q | Np(Q)) & V;
        return (r1 | Np(r1)) & V;
    }
    bool is_qk(u64 Q) const {
        u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1));
        return is_indep(Q) && reach2(Q, all) == all;
    }
};

u64 ok_acyclic(const Digraph& D, u64 S) {
    u64 K = 0, rem = S;
    while (rem) {
        u64 srcs = 0, t = rem;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if ((D.in[u] & rem) == 0) srcs |= (1ULL << u); }
        if (!srcs) return ~0ULL;
        int u = __builtin_ctzll(srcs);
        K |= (1ULL << u);
        rem &= ~((1ULL << u) | (D.out[u] & rem));
    }
    return K;
}

pair<u64, u64> two_set_2okp(const Digraph& D, u64 V, u64 A1, u64 A2) {
    A1 &= V; A2 &= V;
    auto NpV = [&](u64 S) { return D.Np(S) & V; };
    u64 X = A2 & ~NpV(A1);
    u64 tA1 = A1 | X;
    u64 tA2 = A2 & ~X;
    u64 U = tA1 & ~NpV(tA2);
    u64 KU = ok_acyclic(D, U);
    u64 Wp = tA2 & ~NpV(KU);
    u64 KWp = ok_acyclic(D, Wp);
    u64 Q1 = KU | KWp;
    u64 B1 = tA1 & ~KU;
    u64 Y = tA2 & ~KWp;
    u64 Y0 = Y & ~NpV(B1);
    u64 KY0 = ok_acyclic(D, Y0);
    u64 B1p = B1 & ~NpV(KY0);
    u64 KB1p = ok_acyclic(D, B1p);
    u64 Q2 = KY0 | KB1p;
    return {Q1, Q2};
}

pair<u64, u64> case1_2okp1v(const Digraph& D, u64 Rsf, int x, u64 A1, u64 A2) {
    A1 &= Rsf; A2 &= Rsf;
    auto NpH = [&](u64 S) { return D.Np(S) & Rsf; };
    u64 X = A2 & ~NpH(A1);
    u64 tA1 = A1 | X;
    u64 tA2 = A2 & ~X;
    u64 U0 = tA1 & ~NpH(tA2);
    u64 R1 = ((D.in[x] & (U0 | tA2)) == 0) ? (1ULL << x) : 0ULL;
    u64 KU = ok_acyclic(D, U0 & ~D.Np(R1));
    u64 KWp = ok_acyclic(D, tA2 & ~(D.Np(R1) | NpH(KU)));
    u64 Q1 = R1 | KU | KWp;
    u64 B1 = tA1 & ~KU;
    u64 Y0 = (tA2 & ~KWp) & ~NpH(B1);
    u64 R2 = (!R1 && ((D.in[x] & (Y0 | B1)) == 0)) ? (1ULL << x) : 0ULL;
    u64 KY0 = ok_acyclic(D, Y0 & ~D.Np(R2));
    u64 KB1 = ok_acyclic(D, B1 & ~(D.Np(R2) | NpH(KY0)));
    u64 Q2 = R2 | KY0 | KB1;
    return {Q1, Q2};
}

struct PeelRes { u64 I, S_iso, R_sf; };
PeelRes peel_active(const Digraph& D, u64 V, u64 pref_first = 0) {
    u64 rem = V, I = 0, S_iso = 0;
    while (rem) {
        u64 srcs = 0, t = rem;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if ((D.in[u] & rem) == 0) srcs |= (1ULL << u); }
        if (!srcs) break;
        u64 act = 0, s2 = srcs;
        while (s2) { int u = __builtin_ctzll(s2); s2 &= s2 - 1; if (D.out[u] & rem) act |= (1ULL << u); }
        if (act) {
            u64 cand = (act & pref_first) ? (act & pref_first) : act;
            int u = __builtin_ctzll(cand);
            I |= (1ULL << u);
            rem &= ~((1ULL << u) | (D.out[u] & rem));
        } else {
            S_iso |= srcs;
            rem &= ~srcs;
        }
    }
    return {I, S_iso, rem};
}

pair<int, int> eval_rx_and_hplus(const Digraph& D) {
    int n = D.n, x = n - 1;
    u64 all = (1ULL << n) - 1;
    u64 H = all ^ (1ULL << x);
    u64 Npx = D.out[x], Nmx = D.in[x];
    u64 Rx = H & ~Npx;

    int best_rx = 999, best_hp = 999;

    auto pr = peel_active(D, Rx);
    auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, D.A1, D.A2);
    for (u64 Q : {Q1, Q2}) {
        u64 B = pr.I | Q;
        bool hit = (B & Nmx) != 0;
        u64 U = pr.S_iso & ~D.reach2(B, all);
        u64 K = hit ? (B | U) : (B | (1ULL << x));
        if (D.is_qk(K)) best_rx = min(best_rx, __builtin_popcountll(K));
    }

    u64 S_H = 0;
    for (int u = 0; u < n - 1; u++) if ((D.in[u] & H) == 0) S_H |= (1ULL << u);
    auto ph = peel_active(D, H, S_H);
    u64 NpIH = ph.I | (D.Np(ph.I) & H);
    if (Nmx & NpIH) {
        auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, D.A1, D.A2);
        for (u64 Q : {QH1, QH2}) {
            u64 B = ph.I | Q;
            u64 K = B | (ph.S_iso & ~D.reach2(B, all));
            if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
        }
    } else if (Nmx & ph.S_iso) {
        int v = __builtin_ctzll(Nmx & ph.S_iso);
        auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, D.A1, D.A2);
        for (u64 Q : {QH1, QH2}) {
            u64 K = ph.I | Q | (1ULL << v);
            if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
        }
    } else {
        auto [Q1s, Q2s] = case1_2okp1v(D, ph.R_sf, x, D.A1, D.A2);
        for (u64 Q : {Q1s, Q2s}) {
            u64 B = ((Q >> x) & 1) ? ((ph.I & ~Npx) | Q) : (ph.I | Q);
            u64 K = B | (ph.S_iso & ~D.reach2(B, all));
            if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
        }
    }
    return {best_rx, best_hp};
}

int main() {
    mt19937_64 rng(153444);
    int trials = 0, flips = 0, ce_count = 0;
    // Generate random R_core + y + U + S_sink, check if there is a choice of N-(x) <= R_core
    // that breaks BOTH peel_Rx AND peel_H+!
    for (int t = 0; t < 200000; t++) {
        trials++;
        int r = 6 + (rng() % 7);     // 6..12
        int a = 3 + (rng() % 5);     // 3..7
        int b = a + 3 + (rng() % 6); // a+3 .. a+8
        int n = r + 1 + b + a + 1;
        if (n > 34) continue;
        int x = n - 1, y = r;
        Digraph D(n);
        for (int i = 0; i < n - 1; i++) {
            if (rng() & 1) D.A1 |= (1ULL << i);
            else D.A2 |= (1ULL << i);
        }
        auto can = [&](int u, int v) {
            if (u == v) return false;
            bool u1 = (D.A1 >> u) & 1, v1 = (D.A1 >> v) & 1;
            bool u2 = (D.A2 >> u) & 1, v2 = (D.A2 >> v) & 1;
            if (u1 && v1 && u > v) return false;
            if (u2 && v2 && u > v) return false;
            return true;
        };
        for (int i = 0; i < r; i++)
            for (int j = 0; j < r; j++)
                if (can(i, j) && (rng() % 100) < 28) D.add_arc(i, j);
        for (int i = 0; i < r; i++) {
            if ((D.in[i] & ((1ULL << r) - 1)) == 0) {
                for (int k = 0; k < 20; k++) {
                    int j = rng() % r;
                    if (can(j, i)) { D.add_arc(j, i); break; }
                }
            }
        }
        u64 Rmask = (1ULL << r) - 1;
        // x -> y, x -> S_sink
        D.add_arc(x, y);
        for (int s = r + 1 + b; s < r + 1 + b + a; s++) D.add_arc(x, s);
        // R_core -> y
        for (int i = 0; i < r; i++) if ((rng() % 100) < 30) D.add_arc(i, y);
        if ((D.in[y] & Rmask) == 0) D.add_arc(0, y);
        // y -> R_core (can flip two_set_2okp!)
        for (int j = 0; j < r; j++) if (can(y, j) && (rng() % 100) < 35) D.add_arc(y, j);
        // y -> U
        for (int u = r + 1; u < r + 1 + b; u++) D.add_arc(y, u);

        // Compute two_set on R_core (for peel_Rx) and on R_core u {y} u U (for peel_H+)
        auto pr = peel_active(D, Rmask);
        if (pr.R_sf != Rmask) continue;
        auto [Qx1, Qx2] = two_set_2okp(D, Rmask, D.A1, D.A2);
        u64 RsfH = Rmask | (1ULL << y) | (((1ULL << b) - 1) << (r + 1));
        auto [Qh1, Qh2] = two_set_2okp(D, RsfH, D.A1, D.A2);
        u64 r1_h1 = (Qh1 | D.Np(Qh1)) & RsfH;
        u64 r1_h2 = (Qh2 | D.Np(Qh2)) & RsfH;
        u64 c1 = (Qx1 & r1_h1 & r1_h2) & ~(Qh1 | Qh2);
        u64 c2 = (Qx2 & r1_h1 & r1_h2) & ~(Qh1 | Qh2);
        if (!c1 || !c2) continue;
        flips++;
        // Set N-(x) = {v1, v2} where v1 in c1, v2 in c2!
        int v1 = __builtin_ctzll(c1), v2 = __builtin_ctzll(c2);
        D.add_arc(v1, x);
        D.add_arc(v2, x);
        auto [rx, hp] = eval_rx_and_hplus(D);
        int half = n / 2;
        if (min(rx, hp) > half) {
            ce_count++;
            if (ce_count <= 3) {
                cout << "FOUND CE TO peel_Rx + peel_H+! n=" << n << " half=" << half
                     << " r=" << r << " a=" << a << " b=" << b
                     << " rx=" << rx << " hp=" << hp << "\n";
                cout << "A1=" << D.A1 << " A2=" << D.A2 << " edges=[";
                for (int i = 0; i < n; i++) {
                    u64 o = D.out[i];
                    while (o) { int j = __builtin_ctzll(o); o &= o - 1; cout << "(" << i << "," << j << "),"; }
                }
                cout << "]\n";
            }
        }
    }
    cout << "SUMMARY: trials=" << trials << " flips=" << flips << " ce_count=" << ce_count << "\n";
    return 0;
}
