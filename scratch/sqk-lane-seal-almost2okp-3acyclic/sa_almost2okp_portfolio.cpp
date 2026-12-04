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

int eval_peel_v_2ord(const Digraph& D, int v, bool both_orders) {
    int n = D.n;
    u64 all = (1ULL << n) - 1;
    u64 Rv = all & ~((1ULL << v) | D.out[v]);
    auto pr = peel_active(D, Rv);
    int best = 999;
    for (int ord = 0; ord < (both_orders ? 2 : 1); ord++) {
        auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, ord == 0 ? D.A1 : D.A2, ord == 0 ? D.A2 : D.A1);
        for (u64 Q : {Q1, Q2}) {
            u64 B = pr.I | Q;
            bool hit = (B & D.in[v]) != 0;
            u64 U = pr.S_iso & ~D.reach2(B, all);
            u64 K = hit ? (B | U) : (B | (1ULL << v));
            if (D.is_qk(K)) best = min(best, __builtin_popcountll(K));
        }
    }
    return best;
}

int eval_hplus_2ord(const Digraph& D, bool both_orders) {
    int n = D.n, x = n - 1;
    u64 all = (1ULL << n) - 1;
    u64 H = all ^ (1ULL << x);
    u64 Npx = D.out[x], Nmx = D.in[x];
    int best_hp = 999;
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
    for (int ord = 0; ord < (both_orders ? 2 : 1); ord++) {
        u64 X1 = ord == 0 ? D.A1 : D.A2;
        u64 X2 = ord == 0 ? D.A2 : D.A1;
        if (Nmx & NpIH) {
            auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, X1, X2);
            try_hp(QH1); try_hp(QH2);
        } else if (Nmx & ph.S_iso) {
            int v = __builtin_ctzll(Nmx & ph.S_iso);
            auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, X1, X2);
            for (u64 Q : {QH1, QH2}) {
                u64 K = ph.I | Q | (1ULL << v);
                if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
            }
        } else {
            auto [Q1s, Q2s] = case1_2okp1v(D, ph.R_sf, x, X1, X2);
            try_hp(Q1s); try_hp(Q2s);
        }
    }
    return best_hp;
}

int main() {
    // Load W31_rxhp and run SA from it to try to break:
    // (a) 2-order peel_Rx + peel_H+
    // (b) peel_Rx + peel_H+ + peel_Dv (all v in N-(x))
    Digraph W31(31);
    W31.A1 = 496452537ULL; W31.A2 = 577289286ULL;
    vector<pair<int,int>> e31 = {{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,7},{2,0},{2,3},{2,30},{3,1},{4,1},{4,2},{4,30},{5,2},{6,4},{6,8},{6,9},{6,10},{6,11},{6,14},{6,15},{6,16},{6,17},{6,21},{7,1},{7,2},{7,12},{7,13},{7,18},{7,19},{7,20},{7,22},{30,6},{30,7},{30,23},{30,24},{30,25},{30,26},{30,27},{30,28},{30,29}};
    for (auto [u, v] : e31) W31.add_arc(u, v);

    mt19937_64 rng(153777);
    int total = 0, ce_2ord = 0, ce_all3 = 0;
    int max_2ord_m = -999, max_all3_m = -999;

    for (int restart = 0; restart < 1200; restart++) {
        Digraph D = W31;
        // Also perturb starting state slightly on half the restarts
        int n = D.n, half = n / 2, x = n - 1;
        if (restart % 2 == 1) {
            for (int k = 0; k < 5; k++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                bool u1 = (D.A1 >> u) & 1, v1 = (D.A1 >> v) & 1;
                bool u2 = (D.A2 >> u) & 1, v2 = (D.A2 >> v) & 1;
                if (u1 && v1 && u > v) swap(u, v);
                if (u2 && v2 && u > v) swap(u, v);
                if ((D.out[u] >> v) & 1) { if (__builtin_popcountll(D.in[v]) > 1) D.del_arc(u, v); }
                else D.add_arc(u, v);
            }
        }
        auto eval = [&](const Digraph& G) -> pair<int,int> {
            int rx2 = eval_peel_v_2ord(G, x, true);
            int hp2 = eval_hplus_2ord(G, true);
            int b2 = min(rx2, hp2);
            int bd = b2;
            u64 nm = G.in[x];
            while (nm) { int v = __builtin_ctzll(nm); nm &= nm - 1; bd = min(bd, eval_peel_v_2ord(G, v, false)); }
            return {b2, bd};
        };
        auto cur = eval(D);
        double cur_s = cur.first * 10.0 + cur.second * 15.0;
        for (int st = 0; st < 300; st++) {
            total++;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool u1 = (D.A1 >> u) & 1, v1 = (D.A1 >> v) & 1;
            bool u2 = (D.A2 >> u) & 1, v2 = (D.A2 >> v) & 1;
            if (u1 && v1 && u > v) swap(u, v);
            if (u2 && v2 && u > v) swap(u, v);
            bool had = (D.out[u] >> v) & 1;
            if (had) { if (__builtin_popcountll(D.in[v]) <= 1) continue; D.del_arc(u, v); }
            else D.add_arc(u, v);
            auto nxt = eval(D);
            max_2ord_m = max(max_2ord_m, nxt.first - half);
            max_all3_m = max(max_all3_m, nxt.second - half);
            if (nxt.first > half) {
                ce_2ord++;
                if (ce_2ord <= 2) {
                    cout << "CE TO 2-ORDER (peel_Rx + peel_H+)! n=" << n << " half=" << half
                         << " b2=" << nxt.first << " bd=" << nxt.second << "\n";
                }
            }
            if (nxt.second > half) {
                ce_all3++;
                if (ce_all3 <= 2) {
                    cout << "CE TO ALL3 (peel_Rx + peel_H+ + peel_Dv)! n=" << n << " half=" << half
                         << " b2=" << nxt.first << " bd=" << nxt.second << "\n";
                }
            }
            double nxt_s = nxt.first * 10.0 + nxt.second * 15.0;
            double temp = 1.5 * (1.0 - (double)st / 300.0) + 0.05;
            if (nxt_s >= cur_s || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt_s - cur_s) / temp)) {
                cur = nxt; cur_s = nxt_s;
            } else {
                if (had) D.add_arc(u, v); else D.del_arc(u, v);
            }
        }
    }
    cout << "SUMMARY: total=" << total << " ce_2ord=" << ce_2ord << " ce_all3=" << ce_all3
         << " max_2ord_m=" << max_2ord_m << " max_all3_m=" << max_all3_m << "\n";
    return 0;
}
