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
        for (int u = 0; u < n; u++) if (((Q >> u) & 1ULL) && (out[u] & Q)) return false;
        return reach2(Q) == ((1ULL << n) - 1ULL);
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

// Lane 129 Thm 2 on D[M u {x}] where M is source-free 2-OKP (A1, A2) and x in N^+(M):
// Wait: recall the exact 10-line Lane 109 Thm 1 / Lane 129 Thm 2 construction!
// Step 1: On M, get two disjoint QKs (Q1, Q2) with N^+_M[Q1] u N^+_M[Q2] = M.
// Wait: if x is 2-reached by Q1 and Q2, done!
// More generally, in Lane 109 Thm 1 (for A3 = {x}, H = M source-free 2-OKP):
// If Q1 hits N^-(x), Q1 is a QK of D'; if Q2 hits N^-(x), Q2 is a QK of D'.
// What if Q1 doesn't 2-reach x? Then Q1 has no arc to x, AND wait: Q1 might have arc FROM x!
// In Lane 109 Thm 1: Shift X = A2 \ N^+(A1), then put x into...
// Let's implement the EXACT Lane 109 Thm 1 / Lane 129 Thm 2 construction:
// Given H = A1 u A2 sf and A3 = {x} <= N^+(H):
// Let Q1, Q2 be Lane 100 Thm 2 on H: N^+_H[Q1] u N^+_H[Q2] = H.
// Actually, in Lane 129 Thm 2:
// 1. Run Lane 100 Thm 2 on H -> (Q1, Q2) with N^+_H[Q1] u N^+_H[Q2] = H.
//    For each i in {1, 2}, let R_i = A3 \ N^{+,2}_D[Q_i]? No, if x not in N^{+,2}_D[Q_1],
//    then x in N^{+,2}_D[Q_2] (since x has in-neighbor in H = N^+_H[Q_1] u N^+_H[Q_2]!).
//    Then Q_2 is ALREADY a QK of D'!
//    And for Q_1*: set K3 = OK(A3 \ N^+[Q_1]) = {x}, delete N^+(K3) from H, wait:
//    Lane 109 Thm 1 does: Q1* = Q1 \ N^+(K3) u K3? No, Q1* is built by deleting N^+[K3] from H!
//    Let's check: in D' = M u {x}, if we want Q1*, Q2** disjoint QKs of D':
//    Since x has in-neighbor u in M = N^+_M[Q1] u N^+_M[Q2], say u in N^+_M[Q2], so Q2 is a QK of D'!
//    And for Q1*: M \ Q2 is 2-OKP? No! Let's check exact Lane 109 Thm 1:
//    Let (Q1, Q2) be 2-Disj-QK N^+-Cover of M. Suppose Q1 misses N^-[x] (so Q2 2-reaches x!).
//    Wait: Q2 might have arcs FROM x, that's fine because x not in Q2! So Q2 IS a QK of D'!
//    Now in D' - Q2: every v in Q2 has an in-neighbor in M \ Q2 (since M is sf and Q2 is indep)!
//    And in M' = M \ (Q2 u N^+(x)): wait, if x -> v and v in Q2, then Q2 already covers v,
//    and x covers v! So set Q1* = {x} u OK-construction in M \ (Q2 u N^+(x))!
//    YES!! In M' = M \ (Q2 u N^+[x]): Q1* = {x} u (Q1' in M' \ Q2)?
//    Even simpler: since M' = M \ (Q2 u N^+(x)) is 2-OKP, take ANY QK Q1' of M' (using Q1 of two_set_2okp)!
//    Wait: could Q1' have an arc TO x?! If Q1' hits N^-(x), then Q1' 1-reaches x, so Q1' alone (without x)
//    might miss N^+(x) \ Q2? No, Q1' -> x -> N^+(x)!
//    So Q1* = (Q1' & N^-(x)) ? Q1' : (Q1' | {x}) IS A QK OF D' DISJOINT FROM Q2!!
pair<u64, u64> lane129_thm2(const Digraph& D, u64 M, int x, u64 A1, u64 A2) {
    u64 Dp = M | (1ULL << x);
    auto [Q1, Q2] = two_set_2okp(D, M, A1, A2);
    // Check which of Q1, Q2 2-reaches x inside Dp
    auto reaches_x = [&](u64 Q) {
        u64 r1 = Q | nplus(D, Q, Dp);
        return ((r1 | nplus(D, r1, Dp)) >> x) & 1ULL;
    };
    if (reaches_x(Q1) && reaches_x(Q2)) return {Q1, Q2};
    if (reaches_x(Q1)) swap(Q1, Q2);
    // Now Q2 2-reaches x, so Q2 is a QK of Dp!
    // Build Q1* disjoint from Q2: M' = M \ (Q2 u N^+(x))
    u64 Mp = M & ~(Q2 | D.out[x]);
    auto [P1, P2] = two_set_2okp(D, Mp, A1, A2);
    // P1 2-reaches all of Mp!
    // Check if P1 hits N^-(x):
    u64 Q1star = (P1 & D.in[x]) ? P1 : (P1 | (1ULL << x));
    return {Q1star, Q2};
}

int eval_peel_Rx(const Digraph& D, int x, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 rem = all & ~((1ULL << x) | D.out[x]);
    u64 I = 0;
    while (true) {
        int pick = -1;
        for (int pass = 0; pass < 2; pass++) {
            for (int s = 0; s < D.n; s++) {
                if (!((rem >> s) & 1ULL)) continue;
                if ((D.in[s] & rem) != 0 || (D.out[s] & rem) == 0) continue;
                if (pass == 0 && ((D.in[x] >> s) & 1ULL)) continue;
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
        if ((B & D.in[x]) == 0) {
            u64 Q = B | (1ULL << x);
            if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
        } else {
            u64 U = S_iso & ~D.reach2(B);
            u64 Q = B | U;
            if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
        }
    }
    return best;
}

int eval_peel_H_l129(const Digraph& D, int x, u64 A1, u64 A2) {
    u64 all = (1ULL << D.n) - 1ULL;
    u64 rem = all & ~(1ULL << x);
    u64 S_H = 0;
    for (int s = 0; s < D.n; s++)
        if (((rem >> s) & 1ULL) && (D.in[s] & rem) == 0) S_H |= (1ULL << s);
    u64 I = 0;
    while (true) {
        int pick = -1;
        for (int pass = 0; pass < 2; pass++) {
            for (int s = 0; s < D.n; s++) {
                if (!((rem >> s) & 1ULL)) continue;
                if ((D.in[s] & rem) != 0 || (D.out[s] & rem) == 0) continue;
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

    int best = 999;
    auto try_base = [&](u64 B) {
        u64 U = S_iso & ~D.reach2(B);
        u64 Q = B | U;
        if (D.is_qk(Q)) best = min(best, __builtin_popcountll(Q));
        if (D.is_qk(B)) best = min(best, __builtin_popcountll(B));
        if ((B & D.in[x]) == 0 && (B & D.out[x]) == 0) {
            u64 Qx = B | (1ULL << x);
            if (D.is_qk(Qx)) best = min(best, __builtin_popcountll(Qx));
        }
    };

    auto [Q1, Q2] = two_set_2okp(D, R_sf, A1, A2);
    try_base(I | Q1);
    try_base(I | Q2);
    if (R_sf & D.in[x]) {
        auto [P1, P2] = lane129_thm2(D, R_sf, x, A1, A2);
        try_base(I | P1);
        try_base(I | P2);
    }
    return best;
}

int main() {
    // Test our 20-vertex graph (without x -> t, with w2 <-> t)!
    // 0=y, 1=t, 2..5=Z (4 sinks), 6..15=U (10 sinks), 16=w0, 17=w1, 18=w2, 19=x
    int n = 20, x = 19;
    u64 A1 = (1ULL << 0) | (1ULL << 2) | (1ULL << 3) | (1ULL << 4) | (1ULL << 5) | (1ULL << 16) | (1ULL << 18);
    u64 A2 = ((1ULL << 19) - 1ULL) & ~A1;
    Digraph D(n);
    D.add_arc(x, 0);
    for (int z = 2; z <= 5; z++) D.add_arc(x, z);
    for (int u = 6; u <= 15; u++) D.add_arc(0, u);
    D.add_arc(0, 1);
    D.add_arc(1, 16); D.add_arc(1, 17); D.add_arc(1, 18);
    D.add_arc(18, 1); D.add_arc(18, 0);
    D.add_arc(16, 17); D.add_arc(17, 18); D.add_arc(18, 16);
    D.add_arc(16, x); D.add_arc(17, x); D.add_arc(18, x);
    cout << "20v test: sf=" << D.is_source_free()
         << " peel_Rx=" << eval_peel_Rx(D, x, A1, A2)
         << " peel_H_l129=" << eval_peel_H_l129(D, x, A1, A2) << "\n";
    return 0;
}
