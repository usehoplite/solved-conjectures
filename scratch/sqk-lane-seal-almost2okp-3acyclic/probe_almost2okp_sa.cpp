#include <bits/stdc++.h>
using namespace std;

// Fast bitset representation for n <= 64
using u64 = uint64_t;

struct Digraph {
    int n;
    u64 out[64], in[64];
    u64 A1, A2; // H = A1 | A2, x = n-1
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
    bool is_sf(u64 V) const {
        u64 t = V;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if ((in[u] & V) == 0) return false; }
        return true;
    }
};

// Out-kernel of acyclic induced subdigraph S (topological peel from sources)
u64 ok_acyclic(const Digraph& D, u64 S) {
    u64 K = 0, rem = S;
    while (rem) {
        u64 srcs = 0, t = rem;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if ((D.in[u] & rem) == 0) srcs |= (1ULL << u); }
        if (!srcs) return ~0ULL; // not acyclic!
        int u = __builtin_ctzll(srcs);
        K |= (1ULL << u);
        rem &= ~((1ULL << u) | (D.out[u] & rem));
    }
    return K;
}

// Two-Set Lemma 2.2a+ on V = (A1 & V) | (A2 & V)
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

// Greedy Active-Source Peeling on V
struct PeelRes {
    u64 I, S_iso, R_sf;
};
PeelRes peel_active(const Digraph& D, u64 V, u64 pref_first = 0) {
    u64 rem = V, I = 0, S_iso = 0;
    while (rem) {
        u64 srcs = 0, t = rem;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if ((D.in[u] & rem) == 0) srcs |= (1ULL << u); }
        if (!srcs) break;
        // Prefer active sources (and among them, pref_first if any)
        u64 act = 0;
        t = srcs;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if (D.out[u] & rem) act |= (1ULL << u); }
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

struct EvalRes {
    int best_rx;
    int best_h;
    int best_both;
    bool rx_both_hit;
    bool y_sub_sh;
    int U_sz, dx, Y_sz, Y_not_sh;
};

EvalRes eval_peels(const Digraph& D) {
    int n = D.n, x = n - 1;
    u64 all = (1ULL << n) - 1;
    u64 H = all ^ (1ULL << x);
    u64 Npx = D.out[x];
    u64 Nmx = D.in[x];
    u64 Rx = H & ~Npx;

    int best_rx = 999, best_h = 999;

    // 1. peel_Rx
    auto pr = peel_active(D, Rx);
    auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, D.A1, D.A2);
    u64 B1 = pr.I | Q1, B2 = pr.I | Q2;
    bool hit1 = (B1 & Nmx) != 0, hit2 = (B2 & Nmx) != 0;
    u64 U1 = pr.S_iso & ~D.reach2(B1, all);
    u64 U2 = pr.S_iso & ~D.reach2(B2, all);
    auto try_B_rx = [&](u64 B, bool hit, u64 U) {
        if (!hit) {
            u64 K = B | (1ULL << x);
            if (D.is_qk(K)) best_rx = min(best_rx, __builtin_popcountll(K));
        } else {
            u64 K = B | U;
            if (D.is_qk(K)) best_rx = min(best_rx, __builtin_popcountll(K));
        }
    };
    try_B_rx(B1, hit1, U1);
    try_B_rx(B2, hit2, U2);

    // Also try swapped A2, A1 on R_sf? Wait: Lane 152's theorem 1.1 uses ONE pair (Q1, Q2)
    u64 U = U1 & U2;
    u64 Y = Npx & D.Nm(U);
    u64 S_H = 0;
    {
        u64 t = H;
        while (t) { int u = __builtin_ctzll(t); t &= t - 1; if ((D.in[u] & H) == 0) S_H |= (1ULL << u); }
    }
    bool y_sub_sh = ((Y & ~S_H) == 0);

    // 2. peel_H (peeling S_H first, both (A1,A2) and (A2,A1) optional - test single first!)
    auto ph = peel_active(D, H, S_H);
    auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, D.A1, D.A2);
    for (u64 Q : {QH1, QH2}) {
        u64 B = ph.I | Q;
        // Add uncovered S_iso
        u64 uncov = ph.S_iso & ~D.reach2(B, all);
        u64 K = B | uncov;
        if (D.is_qk(K)) best_h = min(best_h, __builtin_popcountll(K));
        // If x is not reached and K doesn't hit Nmx or Npx, try adding x
        if (!(D.reach2(K, all) & (1ULL << x))) {
            if (((K & Nmx) == 0) && ((K & Npx) == 0)) {
                u64 Kx = K | (1ULL << x);
                if (D.is_qk(Kx)) best_h = min(best_h, __builtin_popcountll(Kx));
            }
        }
    }

    return {best_rx, best_h, min(best_rx, best_h), hit1 && hit2, y_sub_sh,
            __builtin_popcountll(U), __builtin_popcountll(Npx),
            __builtin_popcountll(Y), __builtin_popcountll(Y & ~S_H)};
}

Digraph gen_random_almost2acyc(int n, mt19937_64& rng, double p_in, double p_cross, double p_xout, double p_xin) {
    Digraph D(n);
    int x = n - 1;
    int a1_sz = (n - 1) / 2;
    for (int i = 0; i < a1_sz; i++) D.A1 |= (1ULL << i);
    for (int i = a1_sz; i < n - 1; i++) D.A2 |= (1ULL << i);
    uniform_real_distribution<double> U(0.0, 1.0);
    // Acyclic within A1 and A2
    for (int i = 0; i < a1_sz; i++)
        for (int j = i + 1; j < a1_sz; j++)
            if (U(rng) < p_in) D.add_arc(i, j);
    for (int i = a1_sz; i < n - 1; i++)
        for (int j = i + 1; j < n - 1; j++)
            if (U(rng) < p_in) D.add_arc(i, j);
    // Cross arcs between A1 and A2 (digons allowed!)
    for (int i = 0; i < a1_sz; i++)
        for (int j = a1_sz; j < n - 1; j++) {
            if (U(rng) < p_cross) D.add_arc(i, j);
            if (U(rng) < p_cross) D.add_arc(j, i);
        }
    // Arcs incident to x
    for (int i = 0; i < n - 1; i++) {
        if (U(rng) < p_xout) D.add_arc(x, i);
        if (U(rng) < p_xin) D.add_arc(i, x);
    }
    // Make source-free: any vertex with indeg 0 gets an arc from x (if in H) or from a random vertex in H (if x)
    for (int i = 0; i < n - 1; i++) {
        if (D.in[i] == 0) D.add_arc(x, i);
    }
    if (D.in[x] == 0) D.add_arc(rng() % (n - 1), x);
    return D;
}

int main() {
    mt19937_64 rng(1532026);
    int rx_fails = 0, both_fails = 0, thm12_fails = 0, y_not_sh_rx_fails = 0;
    int total_evals = 0;

    // Targeted SA to maximize min(best_rx, best_h) - n/2
    // Specifically target BOTH: (a) general Almost-2-Acyclic, (b) Y <= S_H (audit Thm 1.2), (c) Y not<= S_H
    for (int mode = 0; mode < 2; mode++) {
        int restarts = (mode == 0 ? 400 : 400);
        int steps = 600;
        for (int r = 0; r < restarts; r++) {
            int n = 10 + (rng() % 17); // n = 10..26
            Digraph D = gen_random_almost2acyc(n, rng, 0.15, 0.12, 0.25, 0.20);
            int half = n / 2;
            auto cur = eval_peels(D);
            auto score = [&](const EvalRes& e) -> double {
                double s = (e.best_both - half) * 10.0 + (e.best_rx - half) * 3.0 + (e.best_h - half) * 3.0;
                if (mode == 1) s += (e.Y_not_sh > 0 ? 2.0 : 0.0);
                if (e.rx_both_hit) s += 2.0;
                return s;
            };
            double cur_s = score(cur);

            for (int st = 0; st < steps; st++) {
                total_evals++;
                int x = n - 1;
                int a1_sz = __builtin_popcountll(D.A1);
                // Propose a valid arc flip preserving A1, A2 acyclic and D source-free
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                // Keep A1 acyclic (u < v) and A2 acyclic (u < v)
                bool uA1 = (D.A1 >> u) & 1, vA1 = (D.A1 >> v) & 1;
                bool uA2 = (D.A2 >> u) & 1, vA2 = (D.A2 >> v) & 1;
                if (uA1 && vA1 && u > v) swap(u, v);
                if (uA2 && vA2 && u > v) swap(u, v);
                bool had = (D.out[u] >> v) & 1;
                if (had) {
                    if (__builtin_popcountll(D.in[v]) <= 1) continue; // keep sf
                    D.del_arc(u, v);
                } else {
                    D.add_arc(u, v);
                }
                auto nxt = eval_peels(D);
                if (nxt.best_rx > half) {
                    rx_fails++;
                    if (!nxt.y_sub_sh) y_not_sh_rx_fails++;
                }
                if (nxt.best_both > half) {
                    both_fails++;
                    if (nxt.y_sub_sh) thm12_fails++;
                    if (both_fails <= 5) {
                        cout << "FOUND CE to peel_Rx + peel_H! mode=" << mode
                             << " n=" << n << " half=" << half
                             << " best_rx=" << nxt.best_rx << " best_h=" << nxt.best_h
                             << " y_sub_sh=" << nxt.y_sub_sh << " U=" << nxt.U_sz
                             << " dx=" << nxt.dx << " Y=" << nxt.Y_sz << " Y_not_sh=" << nxt.Y_not_sh << "\n";
                        // Print adjacency list
                        cout << "A1_sz=" << a1_sz << " edges:";
                        for (int i = 0; i < n; i++) {
                            u64 o = D.out[i];
                            while (o) { int j = __builtin_ctzll(o); o &= o - 1; cout << " (" << i << "," << j << ")"; }
                        }
                        cout << "\n";
                    }
                }
                double nxt_s = score(nxt);
                double temp = 1.5 * (1.0 - (double)st / steps) + 0.05;
                if (nxt_s >= cur_s || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt_s - cur_s) / temp)) {
                    cur = nxt; cur_s = nxt_s;
                } else {
                    if (had) D.add_arc(u, v); else D.del_arc(u, v);
                }
            }
        }
    }
    cout << "SUMMARY: total_evals=" << total_evals
         << " rx_fails=" << rx_fails
         << " y_not_sh_rx_fails=" << y_not_sh_rx_fails
         << " both_fails=" << both_fails
         << " thm12_fails=" << thm12_fails << "\n";
    return 0;
}
