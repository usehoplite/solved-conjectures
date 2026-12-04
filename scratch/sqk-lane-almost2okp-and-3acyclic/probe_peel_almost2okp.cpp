#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1ULL << v); in[v] |= (1ULL << u); } }
    void toggle_arc(int u, int v) { if (u != v) { out[u] ^= (1ULL << v); in[v] ^= (1ULL << u); } }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
    bool is_source_free() const {
        for (int i = 0; i < n; i++) if (in[i] == 0) return false;
        return true;
    }
    bool is_qk(u64 Q) const {
        for (int u = 0; u < n; u++)
            if (((Q >> u) & 1ULL) && (out[u] & Q)) return false;
        u64 r1 = Q;
        for (int u = 0; u < n; u++) if ((Q >> u) & 1ULL) r1 |= out[u];
        u64 r2 = r1;
        for (int u = 0; u < n; u++) if ((r1 >> u) & 1ULL) r2 |= out[u];
        u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1ULL));
        return r2 == all;
    }
    u64 reach2(u64 Q) const {
        u64 r1 = Q;
        for (int u = 0; u < n; u++) if ((Q >> u) & 1ULL) r1 |= out[u];
        u64 r2 = r1;
        for (int u = 0; u < n; u++) if ((r1 >> u) & 1ULL) r2 |= out[u];
        return r2;
    }
};

u64 ok_acyclic(const Digraph& D, u64 mask) {
    u64 rem = mask, K = 0;
    while (rem) {
        int s = -1;
        for (int v = 0; v < D.n; v++)
            if (((rem >> v) & 1ULL) && (D.in[v] & rem) == 0) { s = v; break; }
        if (s == -1) return 0;
        K |= (1ULL << s);
        rem &= ~((1ULL << s) | D.out[s]);
    }
    return K;
}

u64 nplus(const Digraph& D, u64 S, u64 mask) {
    u64 res = 0, tmp = S;
    while (tmp) { int u = __builtin_ctzll(tmp); tmp &= tmp - 1; res |= D.out[u]; }
    return res & mask;
}

pair<u64, u64> two_set_2okp(const Digraph& D, u64 M, u64 A1, u64 A2) {
    A1 &= M; A2 &= M;
    u64 X = A2 & ~nplus(D, A1, M);
    u64 tA1 = A1 | X;
    u64 tA2 = A2 & ~X;
    auto ok_tA1 = [&](u64 Z) -> u64 {
        u64 KX = ok_acyclic(D, Z & X);
        u64 Z1 = (Z & A1) & ~nplus(D, KX, M);
        return KX | ok_acyclic(D, Z1);
    };
    u64 U = tA1 & ~nplus(D, tA2, M);
    u64 KU = ok_tA1(U);
    u64 Wp = tA2 & ~nplus(D, KU, M);
    u64 KWp = ok_acyclic(D, Wp);
    u64 Q1 = KU | KWp;

    u64 B1 = tA1 & ~KU;
    u64 Y = tA2 & ~KWp;
    u64 Y0 = Y & ~nplus(D, B1, M);
    u64 KY0 = ok_acyclic(D, Y0);
    u64 B1p = B1 & ~nplus(D, KY0, M);
    u64 KB1p = ok_tA1(B1p);
    u64 Q2 = KY0 | KB1p;
    return {Q1, Q2};
}

// Greedy active-source peeling on D_v = D - N^+[v] (which is 2-OKP whenever v in {x} u N^-(x))
// Returns best QK size found via BOTH Q1 and Q2 on R_sf!
int eval_peel_Dv(const Digraph& D, int v, u64 A1, u64 A2, bool prefer_non_in = true) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 rem = all & ~((1ULL << v) | D.out[v]);
    u64 I = 0;
    while (true) {
        int pick = -1;
        // Find a source of rem with d^+_rem(s) >= 1
        // If prefer_non_in, prefer s not in N^-(v)
        for (int pass = 0; pass < 2; pass++) {
            for (int s = 0; s < D.n; s++) {
                if (!((rem >> s) & 1ULL)) continue;
                if ((D.in[s] & rem) != 0) continue;
                if ((D.out[s] & rem) == 0) continue;
                if (prefer_non_in && pass == 0 && ((D.in[v] >> s) & 1ULL)) continue;
                pick = s;
                break;
            }
            if (pick != -1) break;
        }
        if (pick == -1) break;
        I |= (1ULL << pick);
        rem &= ~((1ULL << pick) | D.out[pick]);
    }
    u64 S_iso = 0;
    for (int s = 0; s < D.n; s++) {
        if (((rem >> s) & 1ULL) && (D.in[s] & rem) == 0) {
            // Must also have (D.out[s] & rem) == 0
            S_iso |= (1ULL << s);
        }
    }
    u64 R_sf = rem & ~S_iso;
    auto [Q1, Q2] = two_set_2okp(D, R_sf, A1, A2);

    int best = 999;
    for (u64 Q0 : {Q1, Q2}) {
        u64 B = I | Q0;
        if ((B & D.in[v]) == 0) {
            u64 Q = B | (1ULL << v);
            if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
        } else {
            u64 U = S_iso & ~D.reach2(B);
            u64 Q = B | U;
            if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
        }
    }
    return best;
}

// Peeling on H = D - {x}:
int eval_peel_H(const Digraph& D, int x, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 rem = all & ~(1ULL << x);
    u64 I = 0;
    while (true) {
        int pick = -1;
        for (int s = 0; s < D.n; s++) {
            if (!((rem >> s) & 1ULL)) continue;
            if ((D.in[s] & rem) != 0) continue;
            if ((D.out[s] & rem) == 0) continue;
            pick = s; break;
        }
        if (pick == -1) break;
        I |= (1ULL << pick);
        rem &= ~((1ULL << pick) | D.out[pick]);
    }
    u64 S_iso = 0;
    for (int s = 0; s < D.n; s++)
        if (((rem >> s) & 1ULL) && (D.in[s] & rem) == 0) S_iso |= (1ULL << s);
    u64 R_sf = rem & ~S_iso;
    auto [Q1, Q2] = two_set_2okp(D, R_sf, A1, A2);
    int best = 999;
    for (u64 Q0 : {Q1, Q2}) {
        u64 B = I | Q0;
        u64 U = S_iso & ~D.reach2(B);
        u64 Q = B | U;
        if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
        if ((B & D.in[x]) == 0 && (B & D.out[x]) == 0) {
            u64 Qx = B | (1ULL << x);
            if (D.is_qk(Qx)) best = min(best, __builtin_popcountll(Qx));
        }
    }
    return best;
}

int main() {
    // 1. Check hand-crafted 17v witness!
    {
        int k = 10, n = k + 7, x = n - 1;
        u64 A1 = (1ULL << 0) | (1ULL << 1) | (1ULL << 2);
        u64 A2 = 0; for (int i = 3; i <= 15; i++) A2 |= (1ULL << i);
        Digraph D(n);
        D.add_arc(x, 0); D.add_arc(x, 1);
        for (int i = 3; i < 3 + k; i++) D.add_arc(0, i);
        D.add_arc(1, 13);
        int W[3] = {2, 14, 15};
        for (int t = 0; t < 3; t++) {
            D.add_arc(W[t], W[(t + 1) % 3]);
            D.add_arc(W[t], x);
            D.add_arc(W[t], 0);
            for (int i = 3; i < 3 + k; i++) D.add_arc(i, W[t]);
            D.add_arc(13, W[t]);
        }
        cout << "Hand-crafted 17v: peel_Rx=" << eval_peel_Dv(D, x, A1, A2)
             << " peel_H=" << eval_peel_H(D, x, A1, A2) << "\n";
    }

    // 2. SA trying to break: (a) peel_Rx alone, (b) peel_Rx + peel_H, (c) peel_Rx + peel_H + peel_Du
    mt19937_64 rng(2026);
    int ce_rx = 0, ce_rxh = 0, ce_all = 0, evals = 0;
    for (int mode = 0; mode < 2; mode++) {
        for (int restart = 0; restart < 500; restart++) {
            int n = 7 + (restart % 14);
            int x = n - 1;
            int m1 = 1 + rng() % (n - 2);
            u64 A1 = 0, A2 = 0;
            for (int i = 0; i < m1; i++) A1 |= (1ULL << i);
            for (int i = m1; i < n - 1; i++) A2 |= (1ULL << i);
            Digraph D(n);
            for (int i = 0; i < m1; i++)
                for (int j = i + 1; j < m1; j++)
                    if (rng() % 4 == 0) D.add_arc(i, j);
            for (int i = m1; i < n - 1; i++)
                for (int j = i + 1; j < n - 1; j++)
                    if (rng() % 4 == 0) D.add_arc(i, j);
            for (int i = 0; i < m1; i++)
                for (int j = m1; j < n - 1; j++) {
                    if (rng() % 5 == 0) D.add_arc(i, j);
                    if (rng() % 5 == 0) D.add_arc(j, i);
                }
            for (int i = 0; i < n - 1; i++) {
                if (D.in[i] == 0) D.add_arc(x, i);
                else {
                    if (rng() % 5 == 0) D.add_arc(x, i);
                    if (rng() % 5 == 0) D.add_arc(i, x);
                }
            }
            if (D.in[x] == 0) D.add_arc(rng() % (n - 1), x);
            if (!D.is_source_free()) continue;

            int half = n / 2;
            auto obj = [&]() {
                int b = eval_peel_Dv(D, x, A1, A2);
                if (mode == 0) return b;
                b = min(b, eval_peel_H(D, x, A1, A2));
                u64 inx = D.in[x];
                while (inx) {
                    int u = __builtin_ctzll(inx); inx &= inx - 1;
                    b = min(b, eval_peel_Dv(D, u, A1, A2));
                }
                return b;
            };
            int cur = obj();
            for (int step = 0; step < 300; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u < m1 && v < m1 && u > v) swap(u, v);
                if (u >= m1 && u < x && v >= m1 && v < x && u > v) swap(u, v);
                D.toggle_arc(u, v);
                if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
                evals++;
                int nxt = obj();
                if (mode == 0 && nxt > half) {
                    ce_rx++;
                    if (ce_rx <= 2) cout << "CE(peel_Rx) n=" << n << " half=" << half << " best=" << nxt << "\n";
                }
                if (mode == 1 && nxt > half) {
                    ce_all++;
                    if (ce_all <= 3) cout << "CE(peel_Rx+H+Du) n=" << n << " half=" << half << " best=" << nxt << "\n";
                }
                if (nxt >= cur || (rng() % 100 < 12)) cur = nxt;
                else D.toggle_arc(u, v);
            }
        }
    }
    cout << "Peel SA evals=" << evals << " CE(peel_Rx)=" << ce_rx << " CE(peel_Rx+H+Du)=" << ce_all << "\n";
    return 0;
}
