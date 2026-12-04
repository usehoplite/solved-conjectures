#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32], all;
    void init(int n_) { n = n_; all = (n == 32 ? ~0u : (1u << n) - 1u); for (int i = 0; i < n; i++) out[i] = in[i] = 0; }
    void add_arc(int u, int v) { if (u == v) return; out[u] |= (1u << v); in[v] |= (1u << u); }
    uint32_t cov1(uint32_t Q) const {
        uint32_t c1 = Q, t = Q;
        while (t) { int u = __builtin_ctz(t); t &= t - 1; c1 |= out[u]; }
        return c1;
    }
};

int safe_s0_num(const Digraph& D, uint32_t I) {
    uint32_t R = D.all & ~D.cov1(I);
    uint32_t S = 0, t = R;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.in[u] & R) == 0) S |= (1u << u); }
    uint32_t S0 = 0, Sp = 0; t = S;
    while (t) { int u = __builtin_ctz(t); t &= t - 1; if ((D.out[u] & R) == 0) S0 |= (1u << u); else Sp |= (1u << u); }
    uint32_t Tp = (D.cov1(Sp) & R) & ~Sp;
    uint32_t Yp = R & ~(S0 | Sp | Tp);
    uint32_t S0_safe = S0, S0_rem = 0;
    while (true) {
        uint32_t evictors = Sp | Yp | S0_rem;
        uint32_t I_safe = 0; t = I;
        while (t) { int x = __builtin_ctz(t); t &= t - 1; if ((D.in[x] & evictors) == 0) I_safe |= (1u << x); }
        uint32_t N1_safe = D.cov1(I_safe) & ~I_safe;
        uint32_t new_safe = 0; t = S0_safe;
        while (t) { int s = __builtin_ctz(t); t &= t - 1; if (D.in[s] & N1_safe) new_safe |= (1u << s); }
        if (new_safe == S0_safe) break;
        S0_rem |= (S0_safe & ~new_safe);
        S0_safe = new_safe;
    }
    uint32_t I_evict = 0, def_in_Q = Sp | S0_rem;
    t = I;
    while (t) { int x = __builtin_ctz(t); t &= t - 1; if (D.in[x] & def_in_Q) I_evict |= (1u << x); }
    return D.n + __builtin_popcount(I) - 2 * __builtin_popcount(I_evict)
           - __builtin_popcount(D.cov1(I) & ~I) - __builtin_popcount(S0_safe)
           + __builtin_popcount(S0_rem) + __builtin_popcount(Sp) - __builtin_popcount(Tp);
}

int main() {
    for (int m : {2, 3, 4, 5}) {
        int n = 5 + 5 * m;
        int thresh = (n % 2 == 0) ? (n + 1) : (n - 1);
        Digraph D; D.init(n);
        for (int i = 0; i < 5; i++) {
            D.add_arc(i, (i + 1) % 5);
            D.add_arc(i, (i + 2) % 5);
            for (int j = 0; j < m; j++) {
                int v = 5 + i * m + j;
                D.add_arc(i, v);
                D.add_arc(v, (i + 1) % 5);
            }
        }
        // Check ALL IS of size 1, 2, 3 hitting N^-[0]
        uint32_t starters = 1u | D.in[0];
        int best1 = 1000, best2 = 1000, best3 = 1000;
        for (int w = 0; w < n; w++) {
            if (!((starters >> w) & 1u)) continue;
            best1 = min(best1, safe_s0_num(D, 1u << w));
            uint32_t na1 = D.all & ~((1u << w) | D.out[w] | D.in[w]);
            for (int u = 0; u < n; u++) {
                if (!((na1 >> u) & 1u)) continue;
                uint32_t I2 = (1u << w) | (1u << u);
                best2 = min(best2, safe_s0_num(D, I2));
                uint32_t na2 = na1 & ~((1u << u) | D.out[u] | D.in[u]);
                for (int x = u + 1; x < n; x++) {
                    if (!((na2 >> x) & 1u)) continue;
                    best3 = min(best3, safe_s0_num(D, I2 | (1u << x)));
                }
            }
        }
        cout << "G_sparse(T_5, m=" << m << ") n=" << n << " (thresh=" << thresh
             << "): best1=" << best1 << " best2=" << best2 << " best3=" << best3 << endl;
    }
    return 0;
}
