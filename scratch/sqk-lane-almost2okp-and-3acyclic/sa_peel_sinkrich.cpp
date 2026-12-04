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
    u64 reach2(u64 Q) const {
        u64 r1 = Q;
        for (int u = 0; u < n; u++) if ((Q >> u) & 1ULL) r1 |= out[u];
        u64 r2 = r1;
        for (int u = 0; u < n; u++) if ((r1 >> u) & 1ULL) r2 |= out[u];
        return r2;
    }
    bool is_qk(u64 Q) const {
        for (int u = 0; u < n; u++)
            if (((Q >> u) & 1ULL) && (out[u] & Q)) return false;
        u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1ULL));
        return reach2(Q) == all;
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

int eval_peel_Dv(const Digraph& D, int v, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 rem = all & ~((1ULL << v) | D.out[v]);
    u64 I = 0;
    while (true) {
        int pick = -1;
        for (int pass = 0; pass < 2; pass++) {
            for (int s = 0; s < D.n; s++) {
                if (!((rem >> s) & 1ULL)) continue;
                if ((D.in[s] & rem) != 0) continue;
                if ((D.out[s] & rem) == 0) continue;
                if (pass == 0 && ((D.in[v] >> s) & 1ULL)) continue;
                pick = s; break;
            }
            if (pick != -1) break;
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

int eval_peel_H(const Digraph& D, int x, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 rem = all & ~(1ULL << x);
    u64 I = 0;
    // Peel S_H first (sources of original H), then any active source
    u64 S_H = 0;
    for (int s = 0; s < D.n; s++)
        if (((rem >> s) & 1ULL) && (D.in[s] & rem) == 0) S_H |= (1ULL << s);
    while (true) {
        int pick = -1;
        for (int pass = 0; pass < 2; pass++) {
            for (int s = 0; s < D.n; s++) {
                if (!((rem >> s) & 1ULL)) continue;
                if ((D.in[s] & rem) != 0) continue;
                if ((D.out[s] & rem) == 0) continue;
                if (pass == 0 && !((S_H >> s) & 1ULL)) continue;
                pick = s; break;
            }
            if (pick != -1) break;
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
    mt19937_64 rng(314159);
    int ce_rxh = 0, ce_all = 0, evals = 0;
    // Sink-rich & sparse SA targeting peel_Rx + peel_H
    for (int restart = 0; restart < 1200; restart++) {
        int n = 7 + (restart % 14);
        int x = n - 1;
        int m1 = 1 + rng() % (n - 2);
        u64 A1 = 0, A2 = 0;
        for (int i = 0; i < m1; i++) A1 |= (1ULL << i);
        for (int i = m1; i < n - 1; i++) A2 |= (1ULL << i);

        // Start very sparse / sink-rich!
        Digraph D(n);
        int num_sinks = (restart % 3 == 0) ? (n / 2) : (rng() % (n - 2));
        for (int i = 0; i < n - 1; i++) {
            if (i < num_sinks) {
                // Sink: give it 1 random in-neighbor
                int p = (rng() % 3 == 0) ? x : (num_sinks + rng() % max(1, n - 1 - num_sinks));
                if (p < n && p != i) {
                    // Respect acyclicity inside A1, A2
                    bool in_same = (i < m1 && p < m1) || (i >= m1 && i < x && p >= m1 && p < x);
                    if (in_same && p > i) p = x;
                    D.add_arc(p, i);
                }
            } else {
                // Non-sink
                for (int j = 0; j < n; j++) {
                    if (i == j) continue;
                    bool in_same = (i < m1 && j < m1) || (i >= m1 && i < x && j >= m1 && j < x);
                    if (in_same && i > j) continue;
                    if (rng() % 6 == 0) D.add_arc(i, j);
                }
            }
        }
        for (int i = 0; i < n - 1; i++) if (D.in[i] == 0) D.add_arc(x, i);
        if (D.in[x] == 0) D.add_arc(n - 2, x);
        if (!D.is_source_free()) continue;

        int half = n / 2;
        auto obj = [&]() { return min(eval_peel_Dv(D, x, A1, A2), eval_peel_H(D, x, A1, A2)); };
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
            if (nxt > half) {
                ce_rxh++;
                int best_all = nxt;
                u64 inx = D.in[x];
                while (inx) {
                    int w = __builtin_ctzll(inx); inx &= inx - 1;
                    best_all = min(best_all, eval_peel_Dv(D, w, A1, A2));
                }
                if (best_all > half) ce_all++;
                if (ce_rxh <= 3) {
                    cout << "CE(peel_Rx+H)! n=" << n << " half=" << half
                         << " rx=" << eval_peel_Dv(D, x, A1, A2)
                         << " h=" << eval_peel_H(D, x, A1, A2)
                         << " all=" << best_all << " m1=" << m1 << "\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " ->";
                        for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                        cout << "\n";
                    }
                }
            }
            if (nxt >= cur || (rng() % 100 < 12)) cur = nxt;
            else D.toggle_arc(u, v);
        }
    }
    cout << "Sink-rich SA evals=" << evals << " CE(peel_Rx+H)=" << ce_rxh << " CE(peel_Rx+H+Du)=" << ce_all << "\n";
    return 0;
}
