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
    // 18-vertex hand-crafted digraph:
    // r = 0
    // A1: s(1), v2(2), k2(3), y1..y5(4..8), w1(9)   [9 verts, acyclic]
    // A2: v3(10), k1(11), x1..x5(12..16), w2(17)    [8 verts, acyclic]
    // Total n = 18, lim = 9
    Digraph D(18);
    // r -> s(1), v2(2), v3(10)
    D.add_arc(0, 1); D.add_arc(0, 2); D.add_arc(0, 10);
    // v2(2) -> x1..x5(12..16) and v2(2) -> k1(11) -> w1(9) -> v2(2), k1(11) -> r(0)
    for (int i = 12; i <= 16; i++) D.add_arc(2, i);
    D.add_arc(2, 11); D.add_arc(11, 9); D.add_arc(9, 2); D.add_arc(11, 0);
    // v3(10) -> y1..y5(4..8) and v3(10) -> k2(3) -> w2(17) -> v3(10), k2(3) -> r(0)
    for (int i = 4; i <= 8; i++) D.add_arc(10, i);
    D.add_arc(10, 3); D.add_arc(3, 17); D.add_arc(17, 10); D.add_arc(3, 0);

    uint32_t A1 = 0, A2 = 0;
    for (int i = 1; i <= 9; i++) A1 |= (1u << i);
    for (int i = 10; i <= 17; i++) A2 |= (1u << i);
    // Check A1, A2 are acyclic (hence OKP):
    // In A1: only arc is 9->2 (acyclic!). In A2: only arc is 17->10 (acyclic!).
    for (int sw = 0; sw < 2; sw++) {
        auto [Q1, Q2] = construct_2okp_IS(D, sw?A2:A1, sw?A1:A2, 1u);
        uint32_t Qd = 1u | (Q2 & ~D.out[0]);
        cout << "sw=" << sw << ": |Q1|=" << __builtin_popcount(Q1) << " ok=" << D.is_qk(Q1)
             << " |Q2|=" << __builtin_popcount(Q2) << " ok=" << D.is_qk(Q2)
             << " |Qd|=" << __builtin_popcount(Qd) << " ok=" << D.is_qk(Qd) << "\n";
    }
    // Check Theorem 4 on r=0:
    uint32_t H = ((1u << 18) - 1u) & ~(1u | D.out[0]);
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
    cout << "Thm4: |K|=" << __builtin_popcount(K) << " |I_src|=" << __builtin_popcount(I_src)
         << " |H|=" << __builtin_popcount(H)
         << " Q_in_ok=" << D.is_qk(1u | K)
         << " Q_out_size=" << __builtin_popcount(K | I_src) << " Q_out_ok=" << D.is_qk(K | I_src) << "\n";
    return 0;
}
