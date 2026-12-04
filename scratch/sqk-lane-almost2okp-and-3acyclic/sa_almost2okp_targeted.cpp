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

int eval_Dv(const Digraph& D, int v, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 M = all & ~((1ULL << v) | D.out[v]);
    auto [Q1, Q2] = two_set_2okp(D, M, A1, A2);
    int best = 999;
    auto try_q = [&](u64 Q) { if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q)); };
    if (Q1 & D.in[v]) try_q(Q1);
    else try_q(Q1 | (1ULL << v));
    if ((Q2 & D.in[v]) == 0) try_q(Q2 | (1ULL << v));
    else try_q(Q2);
    return best;
}

int eval_H(const Digraph& D, int x, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 M = all & ~(1ULL << x);
    auto [Q1, Q2] = two_set_2okp(D, M, A1, A2);
    int best = 999;
    auto try_q = [&](u64 Q) { if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q)); };
    try_q(Q1); try_q(Q2);
    if (((Q1 & D.in[x]) == 0) && ((Q1 & D.out[x]) == 0)) try_q(Q1 | (1ULL << x));
    if (((Q2 & D.in[x]) == 0) && ((Q2 & D.out[x]) == 0)) try_q(Q2 | (1ULL << x));
    return best;
}

int score_rx_h(const Digraph& D, int x, u64 A1, u64 A2) {
    return min(eval_Dv(D, x, A1, A2), eval_H(D, x, A1, A2));
}

int score_rx_h_du(const Digraph& D, int x, u64 A1, u64 A2) {
    int best = min(eval_Dv(D, x, A1, A2), eval_H(D, x, A1, A2));
    u64 inx = D.in[x];
    while (inx) {
        int u = __builtin_ctzll(inx);
        inx &= inx - 1;
        best = min(best, eval_Dv(D, u, A1, A2));
    }
    return best;
}

int score_rx_du(const Digraph& D, int x, u64 A1, u64 A2) {
    int best = eval_Dv(D, x, A1, A2);
    u64 inx = D.in[x];
    while (inx) {
        int u = __builtin_ctzll(inx);
        inx &= inx - 1;
        best = min(best, eval_Dv(D, u, A1, A2));
    }
    return best;
}

int main() {
    // 1. Test our hand-crafted S_big u {s0} u W u {x, y, y0} counterexample to Rx+Du!
    {
        int k = 10;
        // 0=y, 1=y0, 2=w0 (A1); 3..12=S_big, 13=s0, 14=w1, 15=w2 (A2); 16=x
        int n = k + 7;
        int x = n - 1;
        u64 A1 = (1ULL << 0) | (1ULL << 1) | (1ULL << 2);
        u64 A2 = 0;
        for (int i = 3; i <= 15; i++) A2 |= (1ULL << i);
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
        cout << "Hand-crafted n=" << n << " half=" << n / 2
             << " sf=" << D.is_source_free()
             << " Rx=" << eval_Dv(D, x, A1, A2)
             << " H=" << eval_H(D, x, A1, A2)
             << " Rx+Du=" << score_rx_du(D, x, A1, A2)
             << " Rx+H+Du=" << score_rx_h_du(D, x, A1, A2) << "\n";
    }

    // 2. Targeted SA directly maximizing score_rx_h_du with sinks & sparse/dense mixes
    mt19937_64 rng(999);
    int ce_rxh = 0, ce_rxdu = 0, ce_rxhdu = 0, evals = 0;
    for (int mode = 0; mode < 2; mode++) {
        // mode 0: target score_rx_du; mode 1: target score_rx_h_du
        for (int restart = 0; restart < 600; restart++) {
            int n = 7 + (restart % 14); // n = 7..20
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
            auto get_obj = [&]() {
                return (mode == 0) ? score_rx_du(D, x, A1, A2) : score_rx_h_du(D, x, A1, A2);
            };
            int cur = get_obj();
            for (int step = 0; step < 300; step++) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                if (u < m1 && v < m1 && u > v) swap(u, v);
                if (u >= m1 && u < x && v >= m1 && v < x && u > v) swap(u, v);
                D.toggle_arc(u, v);
                if (!D.is_source_free()) { D.toggle_arc(u, v); continue; }
                evals++;
                int nxt = get_obj();
                if (mode == 0 && nxt > half) {
                    ce_rxdu++;
                    if (ce_rxdu <= 2) cout << "SA CE(Rx+Du) n=" << n << " half=" << half << " best=" << nxt << "\n";
                }
                if (mode == 1 && nxt > half) {
                    ce_rxhdu++;
                    if (ce_rxhdu <= 3) cout << "SA CE(Rx+H+Du) n=" << n << " half=" << half << " best=" << nxt << "\n";
                }
                if (nxt >= cur || (rng() % 100 < 12)) cur = nxt;
                else D.toggle_arc(u, v);
            }
        }
    }
    cout << "Targeted SA evals=" << evals << " CE(Rx+Du)=" << ce_rxdu << " CE(Rx+H+Du)=" << ce_rxhdu << "\n";
    return 0;
}
