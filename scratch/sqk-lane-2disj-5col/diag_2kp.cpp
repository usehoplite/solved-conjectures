#include <bits/stdc++.h>
using namespace std;

using u32 = uint32_t;

struct Digraph {
    int n;
    u32 out[32]{};
    u32 in[32]{};
    void clear(int N) { n = N; for (int i = 0; i < 32; ++i) out[i] = in[i] = 0; }
    inline void add_arc(int u, int v) { out[u] |= (1u << v); in[v] |= (1u << u); }
    inline void rem_arc(int u, int v) { out[u] &= ~(1u << v); in[v] &= ~(1u << u); }
    inline bool has_arc(int u, int v) const { return (out[u] >> v) & 1u; }
    bool source_free() const {
        for (int i = 0; i < n; ++i) if (in[i] == 0) return false;
        return true;
    }
    u32 Nplus(u32 S) const {
        u32 r = 0;
        while (S) { int u = __builtin_ctz(S); S &= S - 1; r |= out[u]; }
        return r;
    }
    u32 Nplus_closed(u32 S) const { return S | Nplus(S); }
    bool is_indep(u32 S) const {
        return (S & Nplus(S)) == 0;
    }
    bool is_qk(u32 S) const {
        if (!is_indep(S)) return false;
        u32 d1 = Nplus_closed(S);
        u32 d2 = Nplus_closed(d1);
        return d2 == ((1u << n) - 1u);
    }
};

// Return an out-kernel of D[mask] (returns 0xFFFFFFFF if none)
u32 find_out_kernel(const Digraph& D, u32 mask) {
    u32 res = 0xFFFFFFFFu;
    function<bool(u32, u32, u32)> dfs = [&](u32 undom, u32 avail, u32 cur) -> bool {
        if (undom == 0) { res = cur; return true; }
        int bv = -1, bd = 100;
        u32 t = undom;
        while (t) {
            int v = __builtin_ctz(t);
            t &= t - 1;
            u32 c = ((1u << v) | D.in[v]) & avail;
            int d = __builtin_popcount(c);
            if (d == 0) return false;
            if (d < bd) { bd = d; bv = v; if (d == 1) break; }
        }
        u32 c = ((1u << bv) | D.in[bv]) & avail;
        while (c) {
            int u = __builtin_ctz(c);
            c &= c - 1;
            u32 n_undom = undom & ~((1u << u) | D.out[u]);
            u32 n_avail = avail & ~((1u << u) | D.out[u] | D.in[u]);
            if (dfs(n_undom, n_avail, cur | (1u << u))) return true;
            avail &= ~(1u << u);
        }
        return false;
    };
    dfs(mask, mask, 0);
    return res;
}

// Test Construction A2:
// Given 2-KP partition V = A1 U A2:
// 1. Q1 = Thm 2.3 on A1: W1 = V \ N^+[A1], KW1 = OK(W1), K1' = OK(A1 \ N^+(KW1)), Q1 = KW1 U K1'.
// 2. A2' = A2 \ Q1. W2' = V \ N^+[A2'] <= A1.
// 3. Let Q2_W = OK(W2' \ Q1) !! (Disjoint from Q1!)
//    Let K2' = OK(A2' \ N^+(Q2_W)).
//    Q2 = Q2_W U K2'.
// Check if Q2 is a QK of D and N^+[Q1] U N^+[Q2] = V!
bool test_const_A2(const Digraph& D, u32 A1, u32 A2) {
    u32 all = (1u << D.n) - 1u;
    u32 W1 = all & ~D.Nplus_closed(A1);
    u32 KW1 = find_out_kernel(D, W1);
    u32 A1p = A1 & ~D.Nplus(KW1);
    u32 K1p = find_out_kernel(D, A1p);
    u32 Q1 = KW1 | K1p;

    u32 A2p = A2 & ~Q1;
    u32 W2p = all & ~D.Nplus_closed(A2p);
    u32 KW2p = find_out_kernel(D, W2p & ~Q1);
    u32 A2pp = A2p & ~D.Nplus(KW2p);
    u32 K2p = find_out_kernel(D, A2pp);
    u32 Q2 = KW2p | K2p;

    if ((Q1 & Q2) != 0) return false;
    if (!D.is_qk(Q1) || !D.is_qk(Q2)) return false;
    return (D.Nplus_closed(Q1) | D.Nplus_closed(Q2)) == all;
}

// Test Construction B (Symmetric / D - Q1):
// 1. Q1 = Thm 2.3 on A1.
// 2. In D - Q1, apply Thm 2.3 to A2' = A2 \ Q1:
//    R = V \ Q1. W2_R = R \ N^+_{D[R]}[A2']. KW2 = OK(W2_R), K2' = OK(A2' \ N^+(KW2)), Q2 = KW2 U K2'.
// Check if Q2 is a QK of D!
bool test_const_B(const Digraph& D, u32 A1, u32 A2) {
    u32 all = (1u << D.n) - 1u;
    u32 W1 = all & ~D.Nplus_closed(A1);
    u32 KW1 = find_out_kernel(D, W1);
    u32 A1p = A1 & ~D.Nplus(KW1);
    u32 K1p = find_out_kernel(D, A1p);
    u32 Q1 = KW1 | K1p;

    u32 R = all & ~Q1;
    u32 A2p = A2 & ~Q1;
    u32 W2R = R & ~D.Nplus_closed(A2p); // same as W2p & ~Q1!!
    u32 KW2 = find_out_kernel(D, W2R);
    u32 K2p = find_out_kernel(D, A2p & ~D.Nplus(KW2));
    u32 Q2 = KW2 | K2p;
    return ((Q1 & Q2) == 0) && D.is_qk(Q1) && D.is_qk(Q2) && ((D.Nplus_closed(Q1) | D.Nplus_closed(Q2)) == all);
}

// WAIT: Notice W2R == W2p & ~Q1! They are identical!
// What about Construction C:
// Instead of starting with Q1 = Thm 2.3(A1), what if we:
// 1. Let K1 = OK(A1) (or Q1 = Thm 2.3(A1)), if A2 fails, try swapping A1 and A2!
// Let's test if EITHER (A1->A2) OR (A2->A1) works in Construction A2!

mt19937_64 rng(11223344ULL);

Digraph gen_2acyc(int n, int m, double p_in, double p_cross, bool digons) {
    Digraph D; D.clear(n);
    uniform_real_distribution<double> U(0.0, 1.0);
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (U(rng) < p_in) D.add_arc(i, j);
    for (int i = m; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (U(rng) < p_in) D.add_arc(i, j);
    for (int i = 0; i < m; ++i)
        for (int j = m; j < n; ++j) {
            if (digons) {
                if (U(rng) < p_cross) D.add_arc(i, j);
                if (U(rng) < p_cross) D.add_arc(j, i);
            } else if (U(rng) < p_cross) {
                if (rng() & 1) D.add_arc(i, j);
                else D.add_arc(j, i);
            }
        }
    for (int v = 0; v < n; ++v) {
        if (D.in[v] == 0) {
            int u = (v < m) ? (m + rng() % (n - m)) : (rng() % m);
            if (!digons && D.has_arc(v, u)) D.rem_arc(v, u);
            D.add_arc(u, v);
        }
    }
    return D;
}

int main() {
    int fails_one = 0, fails_both = 0, total = 0;
    for (int n : {6, 8, 10, 12, 14}) {
        int m = n / 2;
        u32 A1 = (1u << m) - 1u;
        u32 A2 = ((1u << n) - 1u) & ~A1;
        for (int t = 0; t < 2000; ++t) {
            Digraph D = gen_2acyc(n, m, 0.45, 0.45, (t % 2 == 1));
            if (!D.source_free()) continue;
            total++;
            bool ok1 = test_const_A2(D, A1, A2);
            bool ok2 = test_const_A2(D, A2, A1);
            if (!ok1) fails_one++;
            if (!ok1 && !ok2) {
                fails_both++;
                if (fails_both <= 3) {
                    cout << "BOTH FAIL at n=" << n << " (dig=" << (t%2) << ") arcs=[";
                    bool f = true;
                    for (int u = 0; u < n; ++u)
                        for (int v = 0; v < n; ++v)
                            if (D.has_arc(u, v)) { if (!f) cout << ","; f = false; cout << "(" << u << "," << v << ")"; }
                    cout << "]\n";
                }
            }
        }
    }
    cout << "2-acyclic total=" << total << " fails_one_dir=" << fails_one << " fails_both_dirs=" << fails_both << "\n";
    return 0;
}
