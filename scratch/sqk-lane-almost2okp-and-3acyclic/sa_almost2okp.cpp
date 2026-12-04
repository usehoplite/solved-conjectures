#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;

struct Digraph {
    int n;
    vector<u64> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void toggle_arc(int u, int v) {
        if (u == v) return;
        out[u] ^= (1ULL << v);
        in[v] ^= (1ULL << u);
    }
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
        for (int v = 0; v < D.n; v++) {
            if (((rem >> v) & 1ULL) && (D.in[v] & rem) == 0) { s = v; break; }
        }
        if (s == -1) return 0; // shouldn't happen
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

// Try Dv for v in {x} u N^-(x)
int eval_Dv(const Digraph& D, int v, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 M = all & ~((1ULL << v) | D.out[v]);
    auto [Q1, Q2] = two_set_2okp(D, M, A1, A2);
    int best = 999;
    auto try_q = [&](u64 Q) {
        if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
    };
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
    auto try_q = [&](u64 Q) {
        if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
    };
    try_q(Q1);
    try_q(Q2);
    if (((Q1 & D.in[x]) == 0) && ((Q1 & D.out[x]) == 0)) try_q(Q1 | (1ULL << x));
    if (((Q2 & D.in[x]) == 0) && ((Q2 & D.out[x]) == 0)) try_q(Q2 | (1ULL << x));
    return best;
}

// Score to MAXIMIZE: best QK size among {Rx, H, Du (u in N^-(x))}
int score_rx_h_du(const Digraph& D, int x, u64 A1, u64 A2, bool include_H) {
    int best = eval_Dv(D, x, A1, A2);
    if (include_H) best = min(best, eval_H(D, x, A1, A2));
    u64 inx = D.in[x];
    while (inx) {
        int u = __builtin_ctzll(inx);
        inx &= inx - 1;
        best = min(best, eval_Dv(D, u, A1, A2));
    }
    return best;
}

// Also test: what if we ONLY allow v = x AND v in Q2(Rx) cap N^-(x)?
int score_rx_q2hit(const Digraph& D, int x, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 M = all & ~((1ULL << x) | D.out[x]);
    auto [Q1, Q2] = two_set_2okp(D, M, A1, A2);
    int best = eval_Dv(D, x, A1, A2);
    u64 hits = Q2 & D.in[x];
    while (hits) {
        int u = __builtin_ctzll(hits);
        hits &= hits - 1;
        best = min(best, eval_Dv(D, u, A1, A2));
    }
    return best;
}

int main() {
    mt19937_64 rng(12345);
    // SA to break score_rx_h_du (and score_rx_q2hit) on n = 7..17
    int found_ce_rxhdu = 0;
    int found_ce_rxdu = 0;
    int found_ce_rxq2 = 0;
    int total_evals = 0;

    for (int restart = 0; restart < 400; restart++) {
        int n = 7 + (restart % 11);
        int x = n - 1;
        int m1 = 1 + (rng() % (n - 2));
        u64 A1 = 0, A2 = 0;
        for (int i = 0; i < m1; i++) A1 |= (1ULL << i);
        for (int i = m1; i < n - 1; i++) A2 |= (1ULL << i);

        Digraph D(n);
        // Random initial valid Almost-2-Acyclic
        for (int i = 0; i < m1; i++)
            for (int j = i + 1; j < m1; j++)
                if (rng() % 3 == 0) D.add_arc(i, j);
        for (int i = m1; i < n - 1; i++)
            for (int j = i + 1; j < n - 1; j++)
                if (rng() % 3 == 0) D.add_arc(i, j);
        for (int i = 0; i < m1; i++)
            for (int j = m1; j < n - 1; j++) {
                if (rng() % 4 == 0) D.add_arc(i, j);
                if (rng() % 4 == 0) D.add_arc(j, i);
            }
        for (int i = 0; i < n - 1; i++) {
            if (D.in[i] == 0) D.add_arc(x, i);
            else {
                if (rng() % 4 == 0) D.add_arc(x, i);
                if (rng() % 4 == 0) D.add_arc(i, x);
            }
        }
        if (D.in[x] == 0) D.add_arc(rng() % (n - 1), x);
        if (!D.is_source_free()) continue;

        int cur = score_rx_h_du(D, x, A1, A2, true);
        int half = n / 2;

        for (int step = 0; step < 300; step++) {
            // Pick a valid arc to toggle (preserving acyclicity in A1 and A2: i<j inside A1 or A2)
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            if (u < m1 && v < m1 && u > v) swap(u, v);
            if (u >= m1 && u < x && v >= m1 && v < x && u > v) swap(u, v);

            D.toggle_arc(u, v);
            if (!D.is_source_free()) {
                D.toggle_arc(u, v);
                continue;
            }
            total_evals++;
            int nxt = score_rx_h_du(D, x, A1, A2, true);
            int nxt_noH = score_rx_h_du(D, x, A1, A2, false);
            int nxt_q2 = score_rx_q2hit(D, x, A1, A2);

            if (nxt > half) {
                found_ce_rxhdu++;
                if (found_ce_rxhdu <= 3) {
                    cout << "CE_RxHDu! n=" << n << " half=" << half << " best=" << nxt << " m1=" << m1 << "\n";
                    for (int i = 0; i < n; i++) {
                        cout << "  " << i << " ->";
                        for (int j = 0; j < n; j++) if (D.has_arc(i, j)) cout << " " << j;
                        cout << "\n";
                    }
                }
            }
            if (nxt_noH > half) found_ce_rxdu++;
            if (nxt_q2 > half) found_ce_rxq2++;

            if (nxt >= cur || (rng() % 100 < 15)) {
                cur = nxt;
            } else {
                D.toggle_arc(u, v);
            }
        }
    }
    cout << "SA total_evals=" << total_evals
         << " CE(Rx+H+Du)=" << found_ce_rxhdu
         << " CE(Rx+Du)=" << found_ce_rxdu
         << " CE(Rx+Q2hit)=" << found_ce_rxq2 << "\n";
    return 0;
}
