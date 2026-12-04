#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    uint32_t out[32], in[32];
    Digraph(int n=0): n(n) { memset(out, 0, sizeof(out)); memset(in, 0, sizeof(in)); }
    void add_arc(int u, int v) { if (u != v) { out[u] |= (1u << v); in[v] |= (1u << u); } }
    uint32_t Nplus(uint32_t S) const {
        uint32_t res = 0;
        for (uint32_t m = S; m; m &= m - 1) res |= out[__builtin_ctz(m)];
        return res;
    }
    bool is_indep(uint32_t Q) const { return (Nplus(Q) & Q) == 0; }
    bool is_qk(uint32_t Q) const {
        uint32_t all = (n == 32 ? ~0u : ((1u << n) - 1u));
        if (!is_indep(Q)) return false;
        uint32_t d1 = Q | Nplus(Q);
        uint32_t d2 = d1 | Nplus(d1);
        return (d2 & all) == all;
    }
};

bool find_ok_bt(const Digraph& D, uint32_t rem, uint32_t& K) {
    if (rem == 0) return true;
    while (true) {
        uint32_t forced = 0;
        for (uint32_t m = rem; m; m &= m - 1) {
            int v = __builtin_ctz(m);
            if ((D.in[v] & rem) == 0) forced |= (1u << v);
        }
        if (!forced) break;
        if (!D.is_indep(K | forced)) return false;
        K |= forced;
        rem &= ~(forced | D.Nplus(forced));
        if (rem == 0) return true;
    }
    int best = -1, best_d = 100;
    for (uint32_t m = rem; m; m &= m - 1) {
        int v = __builtin_ctz(m);
        int d = __builtin_popcount(D.in[v] & rem);
        if (d < best_d) { best_d = d; best = v; }
    }
    if ((D.out[best] & K) == 0 && (D.in[best] & K) == 0) {
        uint32_t K2 = K | (1u << best);
        if (find_ok_bt(D, rem & ~((1u << best) | D.out[best]), K2)) { K = K2; return true; }
    }
    for (uint32_t m = D.in[best] & rem; m; m &= m - 1) {
        int u = __builtin_ctz(m);
        if ((D.out[u] & K) == 0 && (D.in[u] & K) == 0) {
            uint32_t K2 = K | (1u << u);
            if (find_ok_bt(D, rem & ~((1u << u) | D.out[u]), K2)) { K = K2; return true; }
        }
    }
    return false;
}
uint32_t get_ok(const Digraph& D, uint32_t sub) { uint32_t K=0; assert(find_ok_bt(D,sub,K)); return K; }

pair<uint32_t, uint32_t> construct_2okp_IS(const Digraph& D, uint32_t A1, uint32_t A2, uint32_t I) {
    uint32_t X = A2 & ~D.Nplus(A1);
    uint32_t tA1 = A1 | X, tA2 = A2 & ~X;
    uint32_t U = tA1 & ~D.Nplus(tA2);
    uint32_t R1 = 0;
    for (uint32_t m = I; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (U | tA2)) == 0) R1 |= (1u << r);
    }
    uint32_t KU = get_ok(D, U & ~D.Nplus(R1));
    uint32_t KW = get_ok(D, tA2 & ~(D.Nplus(R1) | D.Nplus(KU)));
    uint32_t Q1 = R1 | KU | KW;
    uint32_t B1ss = tA1 & ~KU;
    uint32_t Y0ss = tA2 & ~D.Nplus(B1ss);
    uint32_t R2 = 0;
    for (uint32_t m = I & ~R1; m; m &= m - 1) {
        int r = __builtin_ctz(m);
        if ((D.in[r] & (Y0ss | B1ss)) == 0) R2 |= (1u << r);
    }
    uint32_t KY0 = get_ok(D, Y0ss & ~D.Nplus(R2));
    uint32_t KB1 = get_ok(D, B1ss & ~(D.Nplus(R2) | D.Nplus(KY0)));
    uint32_t Q2 = R2 | KY0 | KB1;
    return {Q1, Q2};
}

int main() {
    // 15-vertex 1-acyclic + 1v: r=0; A1={w(1), v2(2), u(3), x1..x7(4..10), q1..q4(11..14)}, A2=empty
    for (int mode = 0; mode < 2; mode++) {
        Digraph D(15);
        D.add_arc(0, 1); D.add_arc(0, 2);
        D.add_arc(1, 2); D.add_arc(1, 3);
        D.add_arc(2, 3);
        for (int i = 4; i <= 10; i++) D.add_arc(2, i);
        D.add_arc(3, 0);
        for (int i = 11; i <= 14; i++) D.add_arc(3, i);
        if (mode == 1) {
            // Make sink-free! x_i -> r(0), q_i -> r(0)
            for (int i = 4; i <= 10; i++) D.add_arc(i, 0);
            for (int i = 11; i <= 14; i++) D.add_arc(i, 0);
        }
        uint32_t A1 = ((1u << 15) - 1u) & ~1u;
        uint32_t A2 = 0;
        cout << "=== MODE " << mode << " (" << (mode ? "SINK-FREE" : "SINK-BEARING") << ") ===\n";
        for (int sw = 0; sw < 2; sw++) {
            auto [Q1, Q2] = construct_2okp_IS(D, sw?A2:A1, sw?A1:A2, 1u);
            uint32_t Qd = 1u | (Q2 & ~D.out[0]);
            cout << "  sw=" << sw << ": |Q1|=" << __builtin_popcount(Q1) << " ok=" << D.is_qk(Q1)
                 << " |Q2|=" << __builtin_popcount(Q2) << " ok=" << D.is_qk(Q2)
                 << " |Qd|=" << __builtin_popcount(Qd) << " ok=" << D.is_qk(Qd) << "\n";
        }
        // Theorem 4:
        uint32_t H = ((1u << 15) - 1u) & ~(1u | D.out[0]);
        uint32_t K = 0, I_src = 0;
        while (H) {
            uint32_t srcs = 0, iso = 0;
            for (uint32_t m = H; m; m &= m - 1) {
                int v = __builtin_ctz(m);
                if ((D.in[v] & H) == 0) {
                    srcs |= (1u << v);
                    if ((D.out[v] & H) == 0) iso |= (1u << v);
                }
            }
            if (!srcs) break;
            if (iso) { I_src |= iso; H &= ~iso; }
            else { int s = __builtin_ctz(srcs); K |= (1u << s); H &= ~((1u << s) | D.out[s]); }
        }
        cout << "  Thm4: |K|=" << __builtin_popcount(K) << " |I_src|=" << __builtin_popcount(I_src)
             << " Q_in_ok=" << D.is_qk(1u | K)
             << " Q_out_size=" << __builtin_popcount(K | I_src) << " Q_out_ok=" << D.is_qk(K | I_src) << "\n";
        // Check actual small QK: {0, 11, 12, 13, 14} (mode 0) or {2, 11, ...}? Wait in mode 1, q_i -> 0!
        // In mode 1, {1, ...}? No, {0, ...} can't take q_i if q_i -> 0! What is a small QK in mode 1?!
        // Check {2} (size 1): 2 -> 3, x1..x7; 3 -> 0, q1..q4! Wait: does {2} miss w(1)? Yes!
        // What about {3, 4..10}? Size 8. What about {1, ...}? 1 -> 2, 3 -> x1..x7, q1..q4, 0!!
        // {1} (SIZE 1!!) IS A KING IN MODE 1!!
        cout << "  Actual small QK: {0,11..14} ok=" << D.is_qk(1u | (0xFu << 11))
             << " | {1} ok=" << D.is_qk(1u << 1) << "\n";
    }
    return 0;
}
