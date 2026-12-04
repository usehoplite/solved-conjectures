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
        assert(s != -1);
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

// Build P7^ori (n=15): Paley tournament P7 on {0..6}, blowup/split or Lane 129 construction?
// Wait: let's build P7^+ (n=14) and P7^ori (n=15) and verify their 3-acyclic partitions!
// In P7 on {0..6}, i -> j iff (j - i) mod 7 in {1, 2, 4}.
// P7^+ (n=14): vertices 0..6 (P7) + 7..13 (copies/sinks? No, in Lane 148:
// QKs on P7^+ are [0,8,10,12,13], [1,7,11,13], [4,7,8,9,10], [6,9,11,12]).
// Let's test K3-peeling on random 3-acyclic digraphs (n=6..24)!

int eval_k3_lift(const Digraph& D, u64 A1, u64 A2, u64 A3) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 K3 = ok_acyclic(D, A3);
    u64 M = all & ~(K3 | nplus(D, K3, all));
    auto [Q1, Q2] = two_set_2okp(D, M, A1, A2);
    int best = 999;
    auto try_q = [&](u64 Q) {
        if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
    };
    // Chvatal-Lovasz extension of Q1 and Q2 with K3:
    // Add all k in K3 that have no in-neighbor in Q_i!
    auto extend = [&](u64 Q) -> u64 {
        u64 add = K3 & ~nplus(D, Q, all);
        return Q | add;
    };
    try_q(extend(Q1));
    try_q(extend(Q2));
    return best;
}

int main() {
    mt19937_64 rng(777);
    int total = 0, fail_one = 0, fail_3perm = 0, fail_6perm = 0;
    for (int trial = 0; trial < 50000; trial++) {
        int n = 6 + (rng() % 19);
        int m1 = 1 + rng() % (n - 2);
        int m2 = 1 + rng() % (n - m1 - 1);
        int m3 = n - m1 - m2;
        u64 A[3] = {0, 0, 0};
        for (int i = 0; i < m1; i++) A[0] |= (1ULL << i);
        for (int i = m1; i < m1 + m2; i++) A[1] |= (1ULL << i);
        for (int i = m1 + m2; i < n; i++) A[2] |= (1ULL << i);

        Digraph D(n);
        double p_in = (trial % 3 == 0) ? 0.35 : (trial % 3 == 1) ? 0.15 : 0.55;
        double p_dig = (trial % 2 == 0) ? 0.0 : 0.25;
        int lo[3] = {0, m1, m1 + m2}, hi[3] = {m1, m1 + m2, n};
        for (int c = 0; c < 3; c++)
            for (int i = lo[c]; i < hi[c]; i++)
                for (int j = i + 1; j < hi[c]; j++)
                    if (uniform_real_distribution<>(0, 1)(rng) < p_in) D.add_arc(i, j);
        for (int c1 = 0; c1 < 3; c1++)
            for (int c2 = c1 + 1; c2 < 3; c2++)
                for (int i = lo[c1]; i < hi[c1]; i++)
                    for (int j = lo[c2]; j < hi[c2]; j++) {
                        double r = uniform_real_distribution<>(0, 1)(rng);
                        if (r < p_in) {
                            D.add_arc(i, j);
                            if (uniform_real_distribution<>(0, 1)(rng) < p_dig) D.add_arc(j, i);
                        } else if (r < 2 * p_in) {
                            D.add_arc(j, i);
                        }
                    }
        if (!D.is_source_free()) continue;
        total++;
        int half = n / 2;
        int b1 = eval_k3_lift(D, A[0], A[1], A[2]);
        int b3 = min({b1, eval_k3_lift(D, A[1], A[2], A[0]), eval_k3_lift(D, A[2], A[0], A[1])});
        int b6 = min({b3, eval_k3_lift(D, A[1], A[0], A[2]), eval_k3_lift(D, A[2], A[1], A[0]), eval_k3_lift(D, A[0], A[2], A[1])});
        if (b1 > half) fail_one++;
        if (b3 > half) fail_3perm++;
        if (b6 > half) fail_6perm++;
    }
    cout << "3-Acyclic K3-lift: total=" << total
         << " fail_1=" << fail_one
         << " fail_3perm=" << fail_3perm
         << " fail_6perm=" << fail_6perm << "\n";
    return 0;
}
