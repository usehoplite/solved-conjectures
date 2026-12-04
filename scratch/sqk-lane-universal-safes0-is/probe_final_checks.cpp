#include <bits/stdc++.h>
using namespace std;

using u128 = unsigned __int128;
inline int popcnt128(u128 x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
inline int ctz128(u128 x) { uint64_t lo = (uint64_t)x; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64)); }
inline u128 bit128(int i) { return ((u128)1) << i; }
inline u128 all128(int n) { return (n == 128) ? ~((u128)0) : ((((u128)1) << n) - 1); }

struct Digraph {
    int n;
    vector<u128> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= bit128(v); in[v] |= bit128(u); } }
    bool source_free() const { for (int i = 0; i < n; i++) if (!in[i]) return false; return true; }
    bool sink_free() const { for (int i = 0; i < n; i++) if (!out[i]) return false; return true; }
    bool is_oriented() const { for (int i = 0; i < n; i++) if (out[i] & in[i]) return false; return true; }
};

struct Eval {
    int delta, delta_plus, delta_yev;
    int szI, szIev, szNp, szSp, szS0rem, szS0safe, szT, szYp;
};

Eval eval_all(const Digraph& D, u128 I) {
    int n = D.n;
    u128 all = all128(n);
    u128 Np = 0;
    for (u128 m = I; m; m &= m - 1) Np |= D.out[ctz128(m)];
    u128 R = all & ~(I | Np);
    u128 S = 0;
    for (u128 m = R; m; m &= m - 1) {
        int v = ctz128(m);
        if ((D.in[v] & R) == 0) S |= bit128(v);
    }
    u128 S0 = 0, Sp = 0, T = 0;
    for (u128 m = S; m; m &= m - 1) {
        int s = ctz128(m);
        u128 outR = D.out[s] & R;
        if (outR == 0) S0 |= bit128(s);
        else { Sp |= bit128(s); T |= outR; }
    }
    u128 Yp = R & ~(S | T);
    u128 fixed_ev = Sp | Yp;
    u128 A = S0;
    while (true) {
        u128 S0rem = S0 & ~A;
        u128 ev = fixed_ev | S0rem;
        u128 Np_Isafe = 0;
        for (u128 m = I; m; m &= m - 1) {
            int x = ctz128(m);
            if ((D.in[x] & ev) == 0) Np_Isafe |= D.out[x];
        }
        u128 newA = 0;
        for (u128 m = A; m; m &= m - 1) {
            int s = ctz128(m);
            if (D.in[s] & Np_Isafe) newA |= bit128(s);
        }
        if (newA == A) break;
        A = newA;
    }
    u128 S0rem = S0 & ~A;
    u128 gQ = Sp | S0rem;
    int szIev = 0;
    for (u128 m = I; m; m &= m - 1) if (D.in[ctz128(m)] & gQ) szIev++;
    int delta = popcnt128(I) - 2 * szIev - popcnt128(Np) + popcnt128(Sp) + popcnt128(S0rem) - popcnt128(A) - popcnt128(T);

    u128 Np_Sp = 0;
    for (u128 m = Sp; m; m &= m - 1) Np_Sp |= (D.out[ctz128(m)] & Np);
    u128 A2 = S0;
    while (true) {
        u128 S0rem2 = S0 & ~A2;
        u128 ev = fixed_ev | S0rem2;
        u128 Np_Isafe = Np_Sp;
        for (u128 m = I; m; m &= m - 1) {
            int x = ctz128(m);
            if ((D.in[x] & ev) == 0) Np_Isafe |= D.out[x];
        }
        u128 newA = 0;
        for (u128 m = A2; m; m &= m - 1) {
            int s = ctz128(m);
            if (D.in[s] & Np_Isafe) newA |= bit128(s);
        }
        if (newA == A2) break;
        A2 = newA;
    }
    u128 S0rem2 = S0 & ~A2;
    u128 gQ2 = Sp | S0rem2;
    int szIev2 = 0;
    for (u128 m = I; m; m &= m - 1) if (D.in[ctz128(m)] & gQ2) szIev2++;
    int delta_plus = popcnt128(I) - 2 * szIev2 - popcnt128(Np) + popcnt128(Sp) + popcnt128(S0rem2) - popcnt128(A2) - popcnt128(T);

    bool yp_sf_nonempty = (Yp != 0);
    for (u128 m = Yp; m; m &= m - 1) {
        int v = ctz128(m);
        if ((D.in[v] & Yp) == 0) { yp_sf_nonempty = false; break; }
    }
    int szIev_y = 0;
    for (u128 m = I; m; m &= m - 1) {
        int x = ctz128(m);
        if ((D.in[x] & gQ) || (yp_sf_nonempty && ((D.in[x] & Yp) == Yp))) szIev_y++;
    }
    int delta_yev = popcnt128(I) - 2 * szIev_y - popcnt128(Np) + popcnt128(Sp) + popcnt128(S0rem) - popcnt128(A) - popcnt128(T);
    return {delta, delta_plus, delta_yev, popcnt128(I), szIev, popcnt128(Np), popcnt128(Sp), popcnt128(S0rem), popcnt128(A), popcnt128(T), popcnt128(Yp)};
}

int main() {
    cout << "=== 1. 5-COLORABLE C_5[K_2<->] + m SINKS/V (m=4,5,6) ===\n";
    int hcol[10] = {0,1, 2,3, 4,0, 1,2, 3,4};
    for (int m : {4, 5, 6}) {
        int n = 10 * (m + 1);
        Digraph D(n);
        for (int b = 0; b < 5; b++) {
            D.add_arc(2*b, 2*b+1); D.add_arc(2*b+1, 2*b);
            int nb = (b + 1) % 5;
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                    D.add_arc(2*b+i, 2*nb+j);
        }
        u128 C[5] = {0,0,0,0,0};
        for (int i = 0; i < 10; i++) C[hcol[i]] |= bit128(i);
        for (int i = 0; i < 10; i++) {
            for (int t = 0; t < m; t++) {
                int v = 10 + i * m + t;
                D.add_arc(i, v);
                C[(hcol[i] + 1) % 5] |= bit128(v);
            }
        }
        int thr = (n % 2 == 0) ? 1 : 0;
        cout << "m=" << m << " n=" << n << " thr=" << thr << " C_i deltas =";
        int mn = 999, mnp = 999;
        for (int c = 0; c < 5; c++) {
            auto ev = eval_all(D, C[c]);
            cout << " " << ev.delta;
            mn = min(mn, ev.delta);
            mnp = min(mnp, ev.delta_plus);
        }
        auto ev_sub = eval_all(D, bit128(0) | bit128(5));
        cout << " | min_C=" << mn << " min_C+=" << mnp << " sub({0,5})=" << ev_sub.delta
             << (mn > thr ? " *** REFUTES 5-COL COLOR-CLASS!! ***" : "") << "\n";
    }

    cout << "\n=== 2. EXACT DIAGNOSTICS ON BOTH SINK-BEARING ALL-IS CEs ===\n";
    {
        Digraph D(21);
        int qr[3] = {1,2,4};
        for (int i = 0; i < 7; i++) {
            for (int d : qr) D.add_arc(i, (i+d)%7);
            D.add_arc(i, 7 + 2*i); D.add_arc(i, 7 + 2*i + 1);
        }
        auto ev_h = eval_all(D, bit128(0));
        auto ev_z = eval_all(D, bit128(7));
        cout << "P7+2sinks/v (n=21, thr=0):\n";
        cout << "  I={hub 0}:  delta=" << ev_h.delta << " delta+=" << ev_h.delta_plus
             << " delta_yev=" << ev_h.delta_yev
             << " (|Np|=" << ev_h.szNp << ", |S0rem|=" << ev_h.szS0rem << ", |Yp|=" << ev_h.szYp << ")\n";
        cout << "  I={sink 7}: delta=" << ev_z.delta << " delta+=" << ev_z.delta_plus
             << " delta_yev=" << ev_z.delta_yev << "\n";
    }
    {
        vector<int> cnt = {2,2,2,2,2,1};
        Digraph D(17);
        for (int b = 0; b < 3; b++) {
            D.add_arc(2*b, 2*b+1); D.add_arc(2*b+1, 2*b);
            int nb = (b + 1) % 3;
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                    D.add_arc(2*b+i, 2*nb+j);
        }
        int cur = 6;
        for (int i = 0; i < 6; i++) for (int t = 0; t < cnt[i]; t++) D.add_arc(i, cur++);
        cout << "C3[K2<->]+(2,2,2,2,2,1) (n=17, thr=0):\n";
        for (int h : {0, 4, 5}) {
            auto ev = eval_all(D, bit128(h));
            cout << "  I={hub " << h << "}: delta=" << ev.delta << " delta+=" << ev.delta_plus
                 << " delta_yev=" << ev.delta_yev
                 << " (|Np|=" << ev.szNp << ", |S0rem|=" << ev.szS0rem << ", |Yp|=" << ev.szYp << ")\n";
        }
        auto ev_z = eval_all(D, bit128(6));
        cout << "  I={sink 6}: delta=" << ev_z.delta << " delta+=" << ev_z.delta_plus
             << " delta_yev=" << ev_z.delta_yev << "\n";
    }

    cout << "\n=== 3. EXACT CASE BREAKDOWN ON P_11 + 5 LEAVES (n=66, thr=1) ===\n";
    {
        int p = 11, m = 5, n = 66;
        Digraph D(n);
        int qr[5] = {1,3,4,5,9};
        for (int i = 0; i < p; i++) {
            for (int d : qr) D.add_arc(i, (i+d)%p);
            for (int j = 0; j < m; j++) {
                int v = p + i*m + j; D.add_arc(i, v); D.add_arc(v, (i+2)%p);
            }
        }
        int min_1h = 999, min_1l = 999, min_2l = 999, min_hl = 999;
        int min_1h_p = 999, min_1l_p = 999, min_2l_p = 999, min_hl_p = 999;
        for (int i = 0; i < p; i++) {
            auto ev = eval_all(D, bit128(i));
            min_1h = min(min_1h, ev.delta); min_1h_p = min(min_1h_p, ev.delta_plus);
        }
        for (int i = p; i < n; i++) {
            auto ev = eval_all(D, bit128(i));
            min_1l = min(min_1l, ev.delta); min_1l_p = min(min_1l_p, ev.delta_plus);
        }
        for (int i = 0; i < p; i++) {
            for (int j = p; j < n; j++) {
                if ((D.out[i] >> j) & 1) continue;
                if ((D.in[i] >> j) & 1) continue;
                auto ev = eval_all(D, bit128(i) | bit128(j));
                min_hl = min(min_hl, ev.delta); min_hl_p = min(min_hl_p, ev.delta_plus);
            }
        }
        for (int i = p; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                auto ev = eval_all(D, bit128(i) | bit128(j));
                min_2l = min(min_2l, ev.delta); min_2l_p = min(min_2l_p, ev.delta_plus);
            }
        }
        cout << "  1-hub:       min_delta=" << min_1h << " min_delta+=" << min_1h_p << "\n";
        cout << "  1-leaf:      min_delta=" << min_1l << " min_delta+=" << min_1l_p << "\n";
        cout << "  1-hub+1-leaf:min_delta=" << min_hl << " min_delta+=" << min_hl_p << "\n";
        cout << "  2-leaves:    min_delta=" << min_2l << " min_delta+=" << min_2l_p << "\n";
    }
    return 0;
}
