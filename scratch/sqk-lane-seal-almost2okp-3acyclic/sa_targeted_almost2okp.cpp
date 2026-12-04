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

struct EvalRes {
    int best_rx, best_h, best_h_swap, best_both;
    bool rx_both_hit, y_sub_sh;
    int U_sz, dx, Y_sz, Y_not_sh;
};

EvalRes eval_peels(const Digraph& D) {
    int n = D.n, x = n - 1;
    u64 all = (1ULL << n) - 1;
    u64 H = all ^ (1ULL << x);
    u64 Npx = D.out[x], Nmx = D.in[x];
    u64 Rx = H & ~Npx;

    int best_rx = 999, best_h = 999, best_h_swap = 999;

    auto pr = peel_active(D, Rx);
    auto [Q1, Q2] = two_set_2okp(D, pr.R_sf, D.A1, D.A2);
    u64 B1 = pr.I | Q1, B2 = pr.I | Q2;
    bool hit1 = (B1 & Nmx) != 0, hit2 = (B2 & Nmx) != 0;
    u64 U1 = pr.S_iso & ~D.reach2(B1, all);
    u64 U2 = pr.S_iso & ~D.reach2(B2, all);
    for (auto [B, hit, U] : vector<tuple<u64,bool,u64>>{{B1,hit1,U1},{B2,hit2,U2}}) {
        u64 K = hit ? (B | U) : (B | (1ULL << x));
        if (D.is_qk(K)) best_rx = min(best_rx, __builtin_popcountll(K));
    }
    u64 U = U1 & U2;
    u64 Y = Npx & D.Nm(U);
    u64 S_H = 0;
    for (int u = 0; u < n - 1; u++) if ((D.in[u] & H) == 0) S_H |= (1ULL << u);
    bool y_sub_sh = ((Y & ~S_H) == 0);

    auto ph = peel_active(D, H, S_H);
    auto [QH1, QH2] = two_set_2okp(D, ph.R_sf, D.A1, D.A2);
    for (u64 Q : {QH1, QH2}) {
        u64 B = ph.I | Q;
        u64 uncov = ph.S_iso & ~D.reach2(B, all);
        u64 K = B | uncov;
        if (D.is_qk(K)) best_h = min(best_h, __builtin_popcountll(K));
        if (!(D.reach2(K, all) & (1ULL << x))) {
            if (((K & Nmx) == 0) && ((K & Npx) == 0)) {
                u64 Kx = K | (1ULL << x);
                if (D.is_qk(Kx)) best_h = min(best_h, __builtin_popcountll(Kx));
            }
        }
    }
    // Also test peel_H with swapped (A2, A1)
    auto [QH1s, QH2s] = two_set_2okp(D, ph.R_sf, D.A2, D.A1);
    best_h_swap = best_h;
    for (u64 Q : {QH1s, QH2s}) {
        u64 B = ph.I | Q;
        u64 uncov = ph.S_iso & ~D.reach2(B, all);
        u64 K = B | uncov;
        if (D.is_qk(K)) best_h_swap = min(best_h_swap, __builtin_popcountll(K));
    }

    return {best_rx, best_h, best_h_swap, min(best_rx, best_h), hit1 && hit2, y_sub_sh,
            __builtin_popcountll(U), __builtin_popcountll(Npx),
            __builtin_popcountll(Y), __builtin_popcountll(Y & ~S_H)};
}

// Structured sink-rich template:
// Vertices:
// [0 .. r-1] : R_core (2-acyclic, split into A1 and A2)
// [r .. r+y-1] : Y (in N+(x), arcs to U, optionally incoming arcs from R_core!)
// [r+y .. r+y+u-1] : U (in-neighbors ONLY in Y; sinks or arcs to Y/x)
// n-1 : x
Digraph gen_template(int r, int y, int u, bool allow_R_to_Y, mt19937_64& rng) {
    int n = r + y + u + 1;
    Digraph D(n);
    int x = n - 1;
    // Randomly assign each vertex in H = 0..n-2 to A1 or A2
    for (int i = 0; i < n - 1; i++) {
        if (rng() & 1) D.A1 |= (1ULL << i);
        else D.A2 |= (1ULL << i);
    }
    auto can_add = [&](int a, int b) {
        if (a == b) return false;
        bool a1 = (D.A1 >> a) & 1, b1 = (D.A1 >> b) & 1;
        bool a2 = (D.A2 >> a) & 1, b2 = (D.A2 >> b) & 1;
        if (a1 && b1 && a > b) return false;
        if (a2 && b2 && a > b) return false;
        return true;
    };
    uniform_real_distribution<double> U01(0.0, 1.0);
    // R_core: make source-free with digons & cross arcs
    for (int i = 0; i < r; i++) {
        for (int j = 0; j < r; j++) {
            if (can_add(i, j) && U01(rng) < 0.25) D.add_arc(i, j);
        }
    }
    for (int i = 0; i < r; i++) {
        if ((D.in[i] & ((1ULL << r) - 1)) == 0) {
            // Add an arc from another vertex in R_core
            for (int tries = 0; tries < 20; tries++) {
                int j = rng() % r;
                if (can_add(j, i)) { D.add_arc(j, i); break; }
            }
        }
    }
    // x -> Y
    for (int i = r; i < r + y; i++) D.add_arc(x, i);
    // Y -> U (every u in U has >=1 in-neighbor in Y)
    for (int j = r + y; j < r + y + u; j++) {
        int yi = r + (rng() % y);
        if (!can_add(yi, j)) {
            // Put j in opposite part or ensure index order: since yi < j, can_add(yi, j) is ALWAYS true!
        }
        D.add_arc(yi, j);
        for (int yi2 = r; yi2 < r + y; yi2++)
            if (U01(rng) < 0.25) D.add_arc(yi2, j);
    }
    // R_core -> x (several arcs so both Q1, Q2 hit N-(x))
    for (int i = 0; i < r; i++) if (U01(rng) < 0.45) D.add_arc(i, x);
    if (D.in[x] == 0) D.add_arc(0, x);
    // Optionally R_core -> Y (makes Y not<= S_H!)
    if (allow_R_to_Y) {
        for (int i = 0; i < r; i++)
            for (int j = r; j < r + y; j++)
                if (can_add(i, j) && U01(rng) < 0.25) D.add_arc(i, j);
    }
    // Optional Y -> R_core
    for (int i = r; i < r + y; i++)
        for (int j = 0; j < r; j++)
            if (can_add(i, j) && U01(rng) < 0.15) D.add_arc(i, j);
    // Make completely source-free
    for (int i = 0; i < n - 1; i++) if (D.in[i] == 0) D.add_arc(x, i);
    if (D.in[x] == 0) D.add_arc(0, x);
    return D;
}

int main() {
    mt19937_64 rng(153999);
    int total_evals = 0, rx_fails = 0, y_sub_sh_rx_fails = 0, y_not_sh_rx_fails = 0;
    int both_fails = 0, thm12_fails = 0, y_not_sh_both_fails = 0, both_swap_fails = 0;

    for (int mode = 0; mode < 2; mode++) {
        // mode 0: target Y <= S_H (audit Thm 1.2)
        // mode 1: target Y not<= S_H (Target 2)
        for (int restart = 0; restart < 1200; restart++) {
            int r = 4 + (rng() % 11);   // 4..14
            int y = 1 + (rng() % 4);    // 1..4
            int u = y + 2 + (rng() % 9);// y+2 .. y+10
            int n = r + y + u + 1;
            if (n > 30) continue;
            Digraph D = gen_template(r, y, u, mode == 1, rng);
            int half = n / 2;
            auto cur = eval_peels(D);
            auto score = [&](const EvalRes& e) -> double {
                double s = (e.best_both - half) * 15.0 + (e.best_rx - half) * 4.0 + (e.best_h - half) * 4.0;
                if (e.best_h == 999) s += 50.0;
                if (mode == 0 && !e.y_sub_sh) s -= 20.0;
                if (mode == 1 && e.Y_not_sh > 0) s += 3.0;
                if (e.rx_both_hit) s += 2.0;
                return s;
            };
            double cur_s = score(cur);

            for (int st = 0; st < 400; st++) {
                total_evals++;
                int a = rng() % n, b = rng() % n;
                if (a == b) continue;
                bool a1 = (D.A1 >> a) & 1, b1 = (D.A1 >> b) & 1;
                bool a2 = (D.A2 >> a) & 1, b2 = (D.A2 >> b) & 1;
                if (a1 && b1 && a > b) swap(a, b);
                if (a2 && b2 && a > b) swap(a, b);
                bool had = (D.out[a] >> b) & 1;
                if (had) {
                    if (__builtin_popcountll(D.in[b]) <= 1) continue;
                    D.del_arc(a, b);
                } else {
                    D.add_arc(a, b);
                }
                auto nxt = eval_peels(D);
                if (nxt.best_rx > half) {
                    rx_fails++;
                    if (nxt.y_sub_sh) y_sub_sh_rx_fails++;
                    else y_not_sh_rx_fails++;
                }
                if (nxt.best_both > half) {
                    both_fails++;
                    if (nxt.y_sub_sh) thm12_fails++;
                    else y_not_sh_both_fails++;
                    if (min(nxt.best_rx, nxt.best_h_swap) > half) both_swap_fails++;
                    if (both_fails <= 6) {
                        cout << "CE FOUND! mode=" << mode << " n=" << n << " half=" << half
                             << " rx=" << nxt.best_rx << " h=" << nxt.best_h
                             << " h_swap=" << nxt.best_h_swap
                             << " y_sub_sh=" << nxt.y_sub_sh
                             << " U=" << nxt.U_sz << " dx=" << nxt.dx
                             << " Y=" << nxt.Y_sz << " Y_not_sh=" << nxt.Y_not_sh << "\n";
                        cout << "A1_mask=" << D.A1 << " A2_mask=" << D.A2 << "\n";
                        cout << "edges=[";
                        for (int i = 0; i < n; i++) {
                            u64 o = D.out[i];
                            while (o) { int j = __builtin_ctzll(o); o &= o - 1; cout << "(" << i << "," << j << "),"; }
                        }
                        cout << "]\n";
                    }
                }
                double nxt_s = score(nxt);
                double temp = 1.2 * (1.0 - (double)st / 400.0) + 0.05;
                if (nxt_s >= cur_s || uniform_real_distribution<double>(0, 1)(rng) < exp((nxt_s - cur_s) / temp)) {
                    cur = nxt; cur_s = nxt_s;
                } else {
                    if (had) D.add_arc(a, b); else D.del_arc(a, b);
                }
            }
        }
    }
    cout << "SUMMARY: total_evals=" << total_evals
         << " rx_fails=" << rx_fails
         << " (y_sub_sh=" << y_sub_sh_rx_fails << ", y_not_sh=" << y_not_sh_rx_fails << ")"
         << " both_fails=" << both_fails
         << " (thm12_fails=" << thm12_fails << ", y_not_sh_both_fails=" << y_not_sh_both_fails
         << ", both_swap_fails=" << both_swap_fails << ")\n";
    return 0;
}
