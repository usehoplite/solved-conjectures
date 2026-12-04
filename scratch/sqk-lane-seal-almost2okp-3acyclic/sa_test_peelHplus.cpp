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
    u64 Nm(u64 S) const {
        u64 r = 0;
        while (S) { int u = __builtin_ctzll(S); S &= S - 1; r |= in[u]; }
        return r;
    }
    bool is_indep(u64 Q) const {
        u64 t = Q;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if (out[u] & Q) return false; }
        return true;
    }
    u64 reach2(u64 Q, u64 V) const {
        u64 r1 = (Q | Np(Q)) & V;
        u64 r2 = (r1 | Np(r1)) & V;
        return r2;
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

// sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1 on source-free R_sf u {x} (assuming N-(x) & R_sf != 0)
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

    // 1. peel_Rx
    auto pr = peel_active(D, Rx);
    auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, D.A1, D.A2);
    for (u64 Q : {Q1, Q2}) {
        u64 B = pr.I | Q;
        bool hit = (B & Nmx) != 0;
        u64 U = pr.S_iso & ~D.reach2(B, all);
        u64 K = hit ? (B | U) : (B | (1ULL << x));
        if (D.is_qk(K)) best_rx = min(best_rx, __builtin_popcountll(K));
    }

    // 2. peel_H+ (Case H1, H2, H3 with sc_d7a0369db6369e01bae8c6171aacd598bde426a7869a57cf3a84fea2635c915d Thm 1 on R_sf(H) u {x})
    u64 S_H = 0;
    for (int u = 0; u < n - 1; u++) if ((D.in[u] & H) == 0) S_H |= (1ULL << u);
    auto ph = peel_active(D, H, S_H);
    u64 NpIH = ph.I | (D.Np(ph.I) & H);
    if (Nmx & NpIH) {
        // Case H1
        auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, D.A1, D.A2);
        for (u64 Q : {QH1, QH2}) {
            u64 B = ph.I | Q;
            u64 K = B | (ph.S_iso & ~D.reach2(B, all));
            if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
        }
    } else if (Nmx & ph.S_iso) {
        // Case H2
        int v = __builtin_ctzll(Nmx & ph.S_iso);
        auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, D.A1, D.A2);
        for (u64 Q : {QH1, QH2}) {
            u64 K = ph.I | Q | (1ULL << v);
            if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
        }
    } else {
        // Case H3: Nmx <= R_sf(H)
        auto [Q1s, Q2s] = case1_2okp1v(D, ph.R_sf, x, D.A1, D.A2);
        for (u64 Q : {Q1s, Q2s}) {
            u64 B = ((Q >> x) & 1) ? ((ph.I & ~Npx) | Q) : (ph.I | Q);
            u64 K = B | (ph.S_iso & ~D.reach2(B, all));
            if (D.is_qk(K)) best_hp = min(best_hp, __builtin_popcountll(K));
        }
    }
    return {best_rx, best_hp};
}

// Template specifically for the Case H1/H3 obstruction:
// S_sink (a sinks with ONLY x -> s), Y (y vertices with x -> Y, R_core -> Y, Y -> U),
// U (b sinks with ONLY Y -> u), R_core (r vertices, 2-acyclic, R_core -> x, R_core -> Y)
Digraph gen_obstruction(int r, int a, int y, int b, mt19937_64& rng) {
    int n = r + a + y + b + 1;
    Digraph D(n);
    int x = n - 1;
    for (int i = 0; i < n - 1; i++) {
        if (rng() & 1) D.A1 |= (1ULL << i);
        else D.A2 |= (1ULL << i);
    }
    auto can_add = [&](int u, int v) {
        if (u == v) return false;
        bool u1 = (D.A1 >> u) & 1, v1 = (D.A1 >> v) & 1;
        bool u2 = (D.A2 >> u) & 1, v2 = (D.A2 >> v) & 1;
        if (u1 && v1 && u > v) return false;
        if (u2 && v2 && u > v) return false;
        return true;
    };
    uniform_real_distribution<double> U01(0.0, 1.0);
    // R_core: 0..r-1
    for (int i = 0; i < r; i++)
        for (int j = 0; j < r; j++)
            if (can_add(i, j) && U01(rng) < 0.25) D.add_arc(i, j);
    for (int i = 0; i < r; i++) {
        if ((D.in[i] & ((1ULL << r) - 1)) == 0) {
            for (int t = 0; t < 20; t++) {
                int j = rng() % r;
                if (can_add(j, i)) { D.add_arc(j, i); break; }
            }
        }
    }
    // S_sink: r .. r+a-1 (ONLY x -> s)
    for (int i = r; i < r + a; i++) D.add_arc(x, i);
    // Y: r+a .. r+a+y-1 (x -> Y, R_core -> Y)
    for (int i = r + a; i < r + a + y; i++) {
        D.add_arc(x, i);
        int j = rng() % r;
        D.add_arc(j, i); // j < i so always acyclic!
        for (int j2 = 0; j2 < r; j2++) if (U01(rng) < 0.2) D.add_arc(j2, i);
    }
    // U: r+a+y .. r+a+y+b-1 (ONLY Y -> U)
    for (int i = r + a + y; i < r + a + y + b; i++) {
        int yi = r + a + (rng() % y);
        D.add_arc(yi, i);
        for (int yi2 = r + a; yi2 < r + a + y; yi2++) if (U01(rng) < 0.2) D.add_arc(yi2, i);
    }
    // R_core -> x
    for (int i = 0; i < r; i++) if (U01(rng) < 0.35) D.add_arc(i, x);
    if (D.in[x] == 0) D.add_arc(0, x);
    for (int i = 0; i < n - 1; i++) if (D.in[i] == 0) D.add_arc(x, i);
    return D;
}

int main() {
    mt19937_64 rng(153333);
    int total = 0, rx_fails = 0, hp_fails = 0, both_fails = 0;
    for (int restart = 0; restart < 2000; restart++) {
        int r = 5 + (rng() % 10);
        int a = 2 + (rng() % 4);
        int y = 1 + (rng() % 3);
        int b = a + y + 2 + (rng() % 6);
        int n = r + a + y + b + 1;
        if (n > 34) continue;
        Digraph D = gen_obstruction(r, a, y, b, rng);
        int half = n / 2;
        auto cur = eval_rx_and_hplus(D);
        auto score = [&](pair<int,int> p) {
            return min(p.first, p.second) * 15.0 + p.first * 3.0 + p.second * 3.0 - half * 21.0;
        };
        double cur_s = score(cur);

        for (int st = 0; st < 350; st++) {
            total++;
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool u1 = (D.A1 >> u) & 1, v1 = (D.A1 >> v) & 1;
            bool u2 = (D.A2 >> u) & 1, v2 = (D.A2 >> v) & 1;
            if (u1 && v1 && u > v) swap(u, v);
            if (u2 && v2 && u > v) swap(u, v);
            bool had = (D.out[u] >> v) & 1;
            if (had) {
                if (__builtin_popcountll(D.in[v]) <= 1) continue;
                D.del_arc(u, v);
            } else {
                D.add_arc(u, v);
            }
            auto nxt = eval_rx_and_hplus(D);
            if (nxt.first > half) rx_fails++;
            if (nxt.second > half) hp_fails++;
            if (min(nxt.first, nxt.second) > half) {
                both_fails++;
                if (both_fails <= 5) {
                    cout << "CE TO peel_Rx + peel_H+! n=" << n << " half=" << half
                         << " rx=" << nxt.first << " hp=" << nxt.second << "\n";
                    cout << "A1=" << D.A1 << " A2=" << D.A2 << " edges=[";
                    for (int i = 0; i < n; i++) {
                        u64 o = D.out[i];
                        while (o) { int j = __builtin_ctzll(o); o &= o - 1; cout << "(" << i << "," << j << "),"; }
                    }
                    cout << "]\n";
                }
            }
            double nxt_s = score(nxt);
            double temp = 1.2 * (1.0 - (double)st / 350.0) + 0.05;
            if (nxt_s >= cur_s || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt_s - cur_s) / temp)) {
                cur = nxt; cur_s = nxt_s;
            } else {
                if (had) D.add_arc(u, v); else D.del_arc(u, v);
            }
        }
    }
    cout << "SUMMARY: total=" << total << " rx_fails=" << rx_fails
         << " hp_fails=" << hp_fails << " both_fails=" << both_fails << "\n";
    return 0;
}
