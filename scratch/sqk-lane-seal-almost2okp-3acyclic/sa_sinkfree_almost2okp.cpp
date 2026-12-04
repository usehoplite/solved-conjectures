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

pair<int,int> eval_rxhp(const Digraph& D) {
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
    auto try_hp = [&](u64 Q) {
        u64 B = ((Q >> x) & 1) ? ((ph.I & ~Npx) | Q) : (ph.I | Q);
        u64 K = B | (ph.S_iso & ~D.reach2(B, all));
        if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
        if (((B & Nmx) == 0) && ((B & Npx) == 0)) {
            u64 Bx = B | (1ULL << x);
            u64 Kx = Bx | (ph.S_iso & ~D.reach2(Bx, all));
            if (D.is_qk(Kx)) best_hp = min(best_hp, __builtin_popcountll(Kx));
        }
    };
    if (Nmx & NpIH) {
        auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, D.A1, D.A2);
        try_hp(QH1); try_hp(QH2);
    } else if (Nmx & ph.S_iso) {
        int v = __builtin_ctzll(Nmx & ph.S_iso);
        auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, D.A1, D.A2);
        for (u64 Q : {QH1, QH2}) {
            u64 K = ph.I | Q | (1ULL << v);
            if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
        }
    } else {
        auto [Q1s, Q2s] = case1_2okp1v(D, ph.R_sf, x, D.A1, D.A2);
        try_hp(Q1s); try_hp(Q2s);
    }
    return {best_rx, best_hp};
}

int main() {
    // Convert W31_rxhp into a SINK-FREE Almost-2-OKP digraph:
    // Give every sink in S_0={23..29} an arc to a shared vertex w0 deleted by an active source of S_H!
    // Give every sink in U={8..22} an arc to 6 or 7 (in N+(x), so U stays in S_iso(R_x)!!)!
    // WAIT A SECOND! If u in U has arc u -> 6 (digon with 6!), then u is STILL in S_iso(R_x) because 6 is NOT in R_x!!
    // And if s in S_0 has arc s -> w0 (where s0 in S_H has s0 -> w0), then s is STILL in S_iso(H)!!
    Digraph D(33); // 0..30 from W31, plus 31 (s_act in S_H), 32 (w0)
    // Copy W31 with x=32 instead? Keep x=30, put new vertices as 31, 32, swap x to 32
    // Actually just build on n=33 with x=32: map 30->32, 31->30, 32->31
    auto mp = [](int v) { return v == 30 ? 32 : v; };
    vector<pair<int,int>> e31 = {{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,7},{2,0},{2,3},{2,30},{3,1},{4,1},{4,2},{4,30},{5,2},{6,4},{6,8},{6,9},{6,10},{6,11},{6,14},{6,15},{6,16},{6,17},{6,21},{7,1},{7,2},{7,12},{7,13},{7,18},{7,19},{7,20},{7,22},{30,6},{30,7},{30,23},{30,24},{30,25},{30,26},{30,27},{30,28},{30,29}};
    for (auto [u, v] : e31) D.add_arc(mp(u), mp(v));
    D.A1 = 496452537ULL; D.A2 = 577289286ULL;
    // Put 30 (s_act) in A1, 31 (w0) in A2
    D.A1 |= (1ULL << 30); D.A2 |= (1ULL << 31);
    // x=32 -> 30 -> 31 -> 30? No, 31 -> 0 (so 31 is not a sink, and 30 is in S_H!)
    D.add_arc(32, 30); D.add_arc(30, 31); D.add_arc(31, 0);
    // Every s in {23..29} -> 31 (so all s in S_0 are NOT sinks, yet after peeling 30->31, all 23..29 become S_iso(H)!!)
    // Check acyclic: 23..29 in A1 or A2; if s in A2, s < 31 so s -> 31 is acyclic!!
    for (int s = 23; s <= 29; s++) D.add_arc(s, 31);
    // Every u in {8..22} -> 6 (if u in A2, since 6 is in A2? Check if 6 in A1 or A2!)
    // Put u -> 6 if (u in A1) != (6 in A1), else u -> 7!
    int p6 = (D.A1 >> 6) & 1, p7 = (D.A1 >> 7) & 1;
    cout << "p6=" << p6 << " p7=" << p7 << "\n";
    for (int u = 8; u <= 22; u++) {
        int pu = (D.A1 >> u) & 1;
        D.add_arc(u, (pu != p6) ? 6 : 7);
    }
    // Check sink-free & source-free & 2-acyclic!
    bool sf_in = true, sf_out = true;
    for (int i = 0; i < 33; i++) {
        if (D.in[i] == 0) sf_in = false;
        if (D.out[i] == 0) sf_out = false;
    }
    bool a1_ok = (ok_acyclic(D, D.A1) != ~0ULL);
    bool a2_ok = (ok_acyclic(D, D.A2) != ~0ULL);
    auto [rx, hp] = eval_rxhp(D);
    cout << "SINK-FREE W33: sf_in=" << sf_in << " sf_out=" << sf_out
         << " a1_ok=" << a1_ok << " a2_ok=" << a2_ok
         << " n=33 half=16 rx=" << rx << " hp=" << hp << "\n";
    return 0;
}
