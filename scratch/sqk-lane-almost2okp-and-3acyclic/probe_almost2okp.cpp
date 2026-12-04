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
        for (int u = 0; u < n; u++) {
            if ((Q >> u) & 1ULL) {
                if (out[u] & Q) return false;
            }
        }
        u64 r1 = Q;
        for (int u = 0; u < n; u++) if ((Q >> u) & 1ULL) r1 |= out[u];
        u64 r2 = r1;
        for (int u = 0; u < n; u++) if ((r1 >> u) & 1ULL) r2 |= out[u];
        u64 all = (n == 64 ? ~0ULL : ((1ULL << n) - 1ULL));
        return r2 == all;
    }
};

u64 ok_acyclic(const Digraph& D, u64 mask) {
    u64 rem = mask;
    u64 K = 0;
    while (rem) {
        int s = -1;
        for (int v = 0; v < D.n; v++) {
            if (((rem >> v) & 1ULL) && (D.in[v] & rem) == 0) {
                s = v;
                break;
            }
        }
        assert(s != -1);
        K |= (1ULL << s);
        rem &= ~((1ULL << s) | D.out[s]);
    }
    return K;
}

u64 nplus(const Digraph& D, u64 S, u64 mask) {
    u64 res = 0;
    u64 tmp = S;
    while (tmp) {
        int u = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        res |= D.out[u];
    }
    return res & mask;
}

pair<u64, u64> two_set_2okp(const Digraph& D, u64 M, u64 A1, u64 A2) {
    A1 &= M;
    A2 &= M;
    u64 X = A2 & ~nplus(D, A1, M);
    u64 tA1 = A1 | X;
    u64 tA2 = A2 & ~X;

    auto ok_tA1 = [&](u64 Z) -> u64 {
        u64 KX = ok_acyclic(D, Z & X);
        u64 Z1 = (Z & A1) & ~nplus(D, KX, M);
        u64 K1 = ok_acyclic(D, Z1);
        return KX | K1;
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

struct Res {
    int best_alg1 = 999;
    int best_alg2 = 999;
    int best_alg3 = 999;
    int best_alg1_rev = 999;
    int best_alg2_rev = 999;
    int best_alg3_rev = 999;
};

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

Res test_digraph(const Digraph& D, int x, u64 A1, u64 A2) {
    Res r;
    r.best_alg1 = eval_Dv(D, x, A1, A2);
    r.best_alg1_rev = eval_Dv(D, x, A2, A1);
    r.best_alg2 = eval_H(D, x, A1, A2);
    r.best_alg2_rev = eval_H(D, x, A2, A1);
    u64 inx = D.in[x];
    while (inx) {
        int u = __builtin_ctzll(inx);
        inx &= inx - 1;
        r.best_alg3 = min(r.best_alg3, eval_Dv(D, u, A1, A2));
        r.best_alg3_rev = min(r.best_alg3_rev, eval_Dv(D, u, A2, A1));
    }
    return r;
}

int main() {
    mt19937_64 rng(42);
    int total = 0;
    int fail1 = 0, fail2 = 0, fail12 = 0, fail123 = 0, fail_all = 0;
    int hard_case = 0;

    for (int trial = 0; trial < 80000; trial++) {
        int n = 5 + (rng() % 20);
        int x = n - 1;
        int m1 = rng() % (n - 1);
        u64 A1 = 0, A2 = 0;
        for (int i = 0; i < m1; i++) A1 |= (1ULL << i);
        for (int i = m1; i < n - 1; i++) A2 |= (1ULL << i);

        Digraph D(n);
        int mode = trial % 4;
        double p_in = (mode == 0) ? 0.35 : (mode == 1) ? 0.15 : (mode == 2) ? 0.55 : 0.25;
        double p_cross = (mode == 3) ? 0.12 : p_in;
        double p_dig = (trial % 2 == 0) ? 0.0 : 0.25;

        for (int i = 0; i < m1; i++)
            for (int j = i + 1; j < m1; j++)
                if (uniform_real_distribution<>(0, 1)(rng) < p_in) D.add_arc(i, j);
        for (int i = m1; i < n - 1; i++)
            for (int j = i + 1; j < n - 1; j++)
                if (uniform_real_distribution<>(0, 1)(rng) < p_in) D.add_arc(i, j);
        for (int i = 0; i < m1; i++) {
            for (int j = m1; j < n - 1; j++) {
                double r = uniform_real_distribution<>(0, 1)(rng);
                if (r < p_cross) {
                    D.add_arc(i, j);
                    if (uniform_real_distribution<>(0, 1)(rng) < p_dig) D.add_arc(j, i);
                } else if (r < 2 * p_cross) {
                    D.add_arc(j, i);
                }
            }
        }
        for (int i = 0; i < n - 1; i++) {
            if (D.in[i] == 0) D.add_arc(x, i);
            else {
                double r = uniform_real_distribution<>(0, 1)(rng);
                if (r < 0.2) D.add_arc(x, i);
                if (r > 0.7) D.add_arc(i, x);
            }
        }
        if (D.in[x] == 0) D.add_arc(rng() % (n - 1), x);
        if (!D.is_source_free()) continue;

        total++;
        int half = n / 2;
        Res res = test_digraph(D, x, A1, A2);

        u64 all = (1ULL << n) - 1ULL;
        u64 Hmask = all & ~(1ULL << x);
        u64 Rmask = all & ~((1ULL << x) | D.out[x]);
        bool sh = false, sr = false;
        for (int i = 0; i < n - 1; i++) if ((D.in[i] & Hmask) == 0) sh = true;
        for (int i = 0; i < n - 1; i++) if (((Rmask >> i) & 1ULL) && (D.in[i] & Rmask) == 0) sr = true;
        if (sh && sr && (D.in[x] & Rmask)) hard_case++;

        if (res.best_alg1 > half) fail1++;
        if (res.best_alg2 > half) fail2++;
        if (min(res.best_alg1, res.best_alg2) > half) fail12++;
        if (min({res.best_alg1, res.best_alg2, res.best_alg3}) > half) fail123++;
        int best_all = min({res.best_alg1, res.best_alg2, res.best_alg3, res.best_alg1_rev, res.best_alg2_rev, res.best_alg3_rev});
        if (best_all > half) {
            fail_all++;
            if (fail_all <= 5) {
                cout << "FAIL_ALL n=" << n << " half=" << half
                     << " a1=" << res.best_alg1 << " a2=" << res.best_alg2 << " a3=" << res.best_alg3
                     << " a1r=" << res.best_alg1_rev << " a2r=" << res.best_alg2_rev << " a3r=" << res.best_alg3_rev << "\n";
            }
        }
    }

    cout << "Total=" << total << " hard_case=" << hard_case << "\n";
    cout << "fail1(Rx)=" << fail1 << " fail2(H)=" << fail2
         << " fail12(Rx+H)=" << fail12 << " fail123(Rx+H+Du)=" << fail123
         << " fail_all(incl rev)=" << fail_all << "\n";
    return 0;
}
