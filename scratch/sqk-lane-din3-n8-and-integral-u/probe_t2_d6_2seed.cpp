#include <bits/stdc++.h>
using namespace std;

// Target 2: Test 2-seed source-omitting extensions and Airtight U++ on Lane 131's 4/32 witness
// Bip3reg(side=4, digons) + 3p(parity-2), n = 32, sink-free Delta^+ <= 6.

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    bool has_arc(int u, int v) const { return (out[u] >> v) & 1ULL; }
};

// Build Bip3reg(side=4, digons) + 3p(parity-2), n = 32:
// Hubs: left side L = {0,1,2,3}, right side R = {4,5,6,7}.
// K_{4,4} - M with bidirected edges: i in {0..3} <-> 4+j for j != i. (Each hub has 3 hub out-neighbors.)
// Each hub h in {0..7} has 3 partners: p(h, 0), p(h, 1), p(h, 2) = 8 + 3*h + k (k=0,1,2).
// h -> p(h, k) for k=0,1,2. (So each hub has d^+ = 3 + 3 = 6!)
// Parity-2 routing for partners:
// For left hubs h in {0..3}: partners point to right hubs? Wait: in Lane 131, hubs {4..7} were at U++ = 0,
// and hubs {0..3} were at U++ <= -1!
// Let's check parity-2 routing: each partner of hub h points to 2 (or 1) hubs on the target side!
// Specifically, for each hub h in {0..7}, let its 3 hub neighbors be N_H(h) (size 3).
// Under parity-2, let's test the exact partner routing from Lane 128/131:
// Each partner p(h, k) (k=0,1,2) points to the 2 hubs in L (or R) or the 1 hub...
// Wait: let's check both: (a) p(h,k) -> {h' in L} for h in R, and p(h,k) -> {h' in R} for h in L,
// where each partner has d^+ = 1 or 2!

int compute_U_plus_exact(const Digraph& D, int v) {
    // Theorem U+ / U++ on sink-free D:
    // U(v) = {v} u N^+(v), S(v) = Src(D - U(v))
    // Delta(v) = |S(v)| - |N^+(v)| = |S(v)| - d^+(v).
    // Wait: for Theorem U+, a vertex v closes Full Integral SQK if Delta(v) - |T(v)| <= +1
    // where T(v) = Src(D - (U(v) u S(v) u N^+(S(v))))!
    // Wait: let's check exact U++(v):
    // H_0(v) = D - U(v). S(v) = Src(H_0(v)).
    // Wait: in Theorem U+, we put v in Q and omit S(v) (wait: or put S_rep <= S(v) in Q!).
    // Exact Theorem U+ (Lane 120):
    // Choose Q0 = {v} (since v has no arcs from S(v)? Wait: S(v) might have arcs TO v, so if we put S_rep in Q we OMIT v!).
    // Let's recall exact Lane 120 Theorem U+:
    // Let U = {v} u N^+(v), S = Src(D - U) (independent? Not necessarily, wait: sources of D - U have NO in-neighbors in D - U, so S IS INDEPENDENT!).
    // Wait: every s in S has ALL its in-neighbors in U = {v} u N^+(v)!
    // Wait: if we OMIT v and take a minimal subset S_rep <= S that 1-dominates T(v) = Src(D - (U u S u N^+(S)))...
    // No! Let's check BOTH:
    // 1. Standard Theorem U+ quantity: |U(v)| + |S(v)| + |N^+(S(v)) \ (U u S)| - 2|S_rep| >= 0?
    // Let's derive the exact 2-seed condition directly from first principles!
    return 0;
}

// Exact inductive 1-seed and 2-seed source-omitting check for Full Integral SQK (|Q| <= floor(n/2)):
// Given an independent set A (seed, |A| >= 1) in sink-free D:
// Remove W(A) = A u N^+(A) from D.
// Let S = Src(D - W(A)). (Note: S is independent in D - W(A), hence independent in D!)
// Wait: if we include A in Q, we CANNOT include any vertex of S that has an arc TO A!
// Instead, in Source-Omitting (Theorem U / U+):
// We DO NOT put A in Q! Instead we put A in the REMOVED set, wait:
// If we put A in Q, then A 1-dominates N^+(A) and 2-dominates S (since every s in S has an in-neighbor in W(A) = A u N^+(A)!).
// Let R = D - (A u N^+(A) u S).
// If R is source-free, then for ANY Q' in Q(R) with |Q'| <= floor(|R|/2):
//   Wait: Q' might have arcs TO A! If we don't care about arcs from Q' to A? NO, A u Q' must be independent!
//   Instead, remove N^-(A)? No! In Theorem U, we take Q' in Q(R) and set Q = Q' u (A \ N^+(Q'))!
//   Wait: if Q' has an arc to a in A, then a is in N^+(Q'), so a is 1-dominated by Q', N^+(a) is 2-dominated by Q',
//   EXCEPT vertices in S that were ONLY 2-dominated by a (at distance 2 from a) are now at distance 3 from Q'!
//   THAT'S WHY Theorem U puts A in Q AND removes N^+(A) u S? No!
//   In Theorem U (Clow / Lane 120):
//   Let B = A u N^+(A) u S (where S = Src(D - (A u N^+(A)))).
//   Wait: in Theorem U, you take Q' in Q(D - B) (if D - B is source-free!) and...
//   NO! In Clow's Algorithm 1 / Theorem U, you remove A u N^+(A), and if S = Src(D - (A u N^+(A))):
//   You put **S** in Q (or a subset S_rep of S in Q) and **OMIT** A!!
//   Check: if you put A in Q:
//   Every vertex of D - (A u N^+(A)) has NO arc FROM A!
//   Wait: what about arcs FROM D - (A u N^+(A)) TO A?!
//   In a general digraph, a vertex x in Q' could have an arc x -> a for a in A!
//   To avoid that, you put S_rep (or A) FIRST? No: you take Q' in Q(D') where D' = D - (A u N^+(A) u S u N^+(S)),
//   AND you put (A \ N^+(Q'))? No: if you delete N^-[Q']? No, Q' is chosen AFTER!
//   LET'S CHECK THE EXACT SOURCE-OMITTING THEOREM (Theorem U / U+):
//   Let W = {v} u N^+(v), S = Src(D - W).
//   Let D_1 = D - (W u S). Every source of D_1 is in N^+(S) (call T = Src(D_1) <= N^+(S)).
//   If T = empty: D_1 is source-free! Take Q' in Q(D_1) with |Q'| <= floor(|D_1|/2).
//   Now let A_0 = {v} \ N^+(Q')? No, if Q' has an arc to v, then v in N^+(Q'), N^+(v) <= N^{++}[Q'],
//   AND what about S? Every s in S has an in-neighbor in W = {v} u N^+(v). If that in-neighbor is v, s in N^{++}[Q']!
//   What if s in S has an in-neighbor in N^+(v) only?! Then s is at distance 3 from Q'!
//   SO INSTEAD: take Q_0 = Q' u (S \ N^+(Q'))?
//   Wait: S is independent, and NO vertex of D_1 has an arc TO S (because S = Src(D - W) has ALL its in-neighbors in W!)!
//   OH!! YES!! THAT'S IT!!
//   Because S = Src(D - W), there are **ZERO ARCS FROM D_1 TO S**!!
//   There may be arcs FROM S TO D_1 (specifically to T = Src(D_1) and other vertices in N^+(S))!
//   So if you take Q' in Q(D - (W u S u N^+(S))), there are ZERO arcs in EITHER direction between Q' and S!!
//   Wait: check that!!
//   Let H = D - (W u S u N^+(S)).
//   - No arc from H to S (since S = Src(D - W) has all in-neighbors in W).
//   - No arc from S to H (since N^+(S) was deleted!).
//   - Therefore, for ANY Q' in Q(H), **S u Q' IS INDEPENDENT**!!
//   - Wait: what about W = {v} u N^+(v)?
//     If v has NO arc from S and NO arc from Q', we can add v... wait: S CAN have arcs to v or N^+(v)!
//     Even better: if we set Q = (Q' u S_rep) u ({v} if no conflict with S_rep u Q')...
//   Let's test the EXACT size gain of 2-seed W = A u N^+(A) (with A independent, |A| = 2) right here!

Digraph make_bip3reg_4_3p_parity2() {
    // 8 hubs: L={0,1,2,3}, R={4,5,6,7}
    // K_{4,4}-M bidirected: i <-> 4+j for j != i
    // 3 partners per hub h: 8 + 3*h + k (k=0,1,2), with h -> p(h,k)
    // Parity-2 partner routing:
    // For h in {0..3} (L), its 3 hub neighbors are R \ {4+h}.
    // For h in {4..7} (R), its 3 hub neighbors are L \ {h-4}.
    // Let's route partners of L to L (or R) with out-degree 1 or 2 so that U++ is maximized.
    Digraph D(32);
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            if (i == j) continue;
            D.add_arc(i, 4 + j);
            D.add_arc(4 + j, i);
        }
    }
    for (int h = 0; h < 8; ++h) {
        for (int k = 0; k < 3; ++k) {
            int p = 8 + 3 * h + k;
            D.add_arc(h, p);
        }
    }
    // Parity-2 routing:
    // For h in L (0..3): partners p(h,0), p(h,1), p(h,2) -> (h+1)%4, (h+2)%4, (h+3)%4?
    // Wait: if h's partners point to 2 hubs on R or L:
    // Let's check exact U++ for several parity-2 routings to reproduce 4/32!
    // In Lane 131: hubs {4,5,6,7} were at U++=0, hubs {0,1,2,3} were at U++<=-1!
    // For hub h in R (4..7): N^+(h) = (L \ {h-4}) u {3 partners of h}.
    // For U++(h) = 0: |S(h)| must be 9 (the 3*3 partners of the 3 hubs in L \ {h-4}!).
    // For those 9 partners to be in S(h) = Src(D - N^+[h]), their ONLY in-neighbor must be their parent hub (true, d^-=1).
    // And for T(h) = Src(D - (N^+[h] u S(h))) to have |T(h)| = 2 (the 2 hubs? No, 1 hub h-4 in L and 3 hubs in R \ {h}?):
    // Wait: h-4 in L has in-neighbors R \ {h}, so h-4 is NOT a source of D - (N^+[h] u S(h))!
    // The 3 hubs in R \ {h} have in-neighbors L \ {h-4} (all in N^+(h)!) AND h-4 (NOT in N^+(h)!).
    // So to make a hub in R \ {h} have in-neighbors ONLY in N^+(h) u S(h)... it already has in-neighbor h-4!
    // Unless partners of L point to L (specifically to h-4) and partners of R point to R?!
    // Let's test!
    for (int i = 0; i < 4; ++i) {
        // Partners of L-hub i point to the 3 OTHER L-hubs? No, that gives d^+(p)=1.
        // Wait: parity-2 means 2 partners point to one target and 1 to another, or p -> 2 targets!
        int j1 = (i + 1) % 4, j2 = (i + 2) % 4, j3 = (i + 3) % 4;
        D.add_arc(8 + 3 * i + 0, j1);
        D.add_arc(8 + 3 * i + 1, j2);
        D.add_arc(8 + 3 * i + 2, j3);
    }
    for (int i = 0; i < 4; ++i) {
        int h = 4 + i;
        int t1 = 4 + (i + 1) % 4, t2 = 4 + (i + 2) % 4, t3 = 4 + (i + 3) % 4;
        D.add_arc(8 + 3 * h + 0, t1);
        D.add_arc(8 + 3 * h + 1, t2);
        D.add_arc(8 + 3 * h + 2, t3);
    }
    return D;
}

// Compute exact 1-seed and 2-seed "Clean Surplus" for sink-free D:
// For an independent set A (|A| = 1 or 2):
//   W = A u N^+(A)
//   S = Src(D - W)   (all in-neighbors of S are in W, so S is independent and has no arcs from D - (W u S))
//   Now let's test the DIRECT source-omitting reduction:
//   In Theorem U+ (|A|=1, A={v}):
//     We choose S_rep <= S, and remove B = W u S u N^+(S_rep)?
//     Actually, let's check BOTH:
//     (a) Include A in Q: need to remove N^-[A] u N^+(A) u S? No, if A in Q, remove W u N^-(A)... then N^-(A) might have uncovered vertices!
//     (b) Omit A, include S_rep <= S in Q:
//         For Q = S_rep u Q' (where Q' is a QK of H = D - (W u S u ...)):
//         We need: (1) S_rep u Q' independent => H disjoint from N^+[S_rep] u N^-(S_rep). Since N^-(S_rep) <= W, we just need H <= D - (W u S u N^+(S_rep)).
//         (2) Q 2-dominates ALL of D:
//             - H is 2-dominated by Q'
//             - S_rep u N^+(S_rep) is 1-dominated by S_rep
//             - What about W and S \ S_rep?!
//               In Theorem U+: v in W is added to Q IF v has no arcs to/from S_rep u Q' (or S_rep 2-dominates W u S)!
//         Let's compute the exact Theorem U+ surplus:
//         For ANY independent seed A with |A|=k:
//         W = A u N^+(A), S = Src(D - W).
//         If we remove W u S: let T = Src(D - (W u S)).
//         Every t in T has ALL its in-neighbors in W u S, and at least one in S (since t not in S = Src(D - W)).
//         If we pick S_rep <= S that 1-dominates T, then H_rem = D - (W u S u N^+(S_rep))? Wait: H_rem might have NEW sources in N^+(N^+(S_rep))!
//         NO! In Theorem U+, you ONLY delete W u S (NOT N^+(S_rep)!) and instead of requiring Q' disjoint from N^+(S_rep),
//         you take Q' in Q(D - (W u S) - N^+(S_rep))? Wait: let's check what happens on our 32-vertex witness!
int main() {
    Digraph D = make_bip3reg_4_3p_parity2();
    uint64_t full = (1ULL << D.n) - 1;
    // Check 1-seed Delta(v) = |S(v)| - d^+(v) for all v
    int min_delta1 = 1e9;
    for (int v = 0; v < D.n; ++v) {
        uint64_t W = (1ULL << v) | D.out[v];
        uint64_t rem = full & ~W;
        uint64_t S = 0;
        for (int u = 0; u < D.n; ++u)
            if (((rem >> u) & 1ULL) && (D.in[u] & rem) == 0) S |= (1ULL << u);
        int d = __builtin_popcountll(S) - __builtin_popcountll(D.out[v]);
        min_delta1 = min(min_delta1, d);
        if (v < 8) {
            uint64_t rem2 = rem & ~S;
            uint64_t T = 0;
            for (int u = 0; u < D.n; ++u)
                if (((rem2 >> u) & 1ULL) && (D.in[u] & rem2) == 0) T |= (1ULL << u);
            cout << "Hub " << v << ": d+=" << __builtin_popcountll(D.out[v])
                 << " |S|=" << __builtin_popcountll(S)
                 << " Delta=" << d
                 << " |T|=" << __builtin_popcountll(T) << "\n";
        }
    }
    cout << "Min 1-seed Delta = " << min_delta1 << "\n";

    // Check 2-seed Delta(u,v) = |S(u,v)| - |N^+(u,v)| for all independent pairs {u,v}
    // For 2-seed: |W| = 2 + |N^+(u,v)|. We need |W| + |S| >= 2(|A| + |S_used|)?
    // Specifically, in 2-seed Theorem U (omitting S, putting A={u,v} in Q? Wait: if A in Q, we need Q' to not have arcs to A!):
    // In Theorem U (Clow's source-omitting): we take Q = (Q' \ ...) u A where Q' in Q(D - W - S),
    // Wait: if we just check |S(A)| - |N^+(A)| (the exact 2-seed Delta(A) = |S| - (|W| - 2)):
    // Because |W u S| - 2(|A| + |S_extra|) = (2 + |N^+(A)| + |S|) - 2(2 + ...) = |N^+(A)| + |S| - 2...
    // WAIT: if we put S into Q (or omit S and put A into Q):
    // In Theorem U for |A| = 1: we put {v} in Q (size 1) and OMIT S (size |S|), removing W u S (size 1 + d^+ + |S|)...
    // Wait: NO! In Theorem U, you put v in Q (cost 1) and remove W (size 1 + d^+(v)), and S (size |S|) is 2-dominated by v,
    // EXCEPT you might have to add S_rep to Q (or keep S in D')!
    // Wait: in Theorem U: you remove W = {v} u N^+(v) AND S = Src(D - W).
    // In the remaining graph D' = D - (W u S): every s in S is ALREADY 2-dominated by {v}!
    // Wait: if Q' is a QK of D' = D - (W u S), and we set Q = Q' u {v} (if no arc Q' -> v) or Q = Q' (if arc Q' -> v):
    //   WAIT A SECOND!! If there IS an arc x -> v (x in Q'), then v is 1-dominated by Q', N^+(v) is 2-dominated by Q',
    //   so the ONLY uncovered vertices are in S! So we add S_uncov <= S to Q' (no arcs from Q' to S because S = Src(D - W)!)!
    //   Wait: S_uncov could have arcs TO Q'! So we remove Q' n N^+(S_uncov) from Q'?! No, that's why Theorem U uses Delta(v) = |S(v)| - d^+(v) <= 1!
    //   Check: if |S(A)| <= |N^+(A)| + 2 - |A|? Let's check min (|S(A)| - |N^+(A)|) over all independent pairs A={u,v}!
    int min_delta2 = 1e9;
    pair<int,int> best_pair = {-1,-1};
    for (int u = 0; u < D.n; ++u) {
        for (int v = u + 1; v < D.n; ++v) {
            if (D.has_arc(u, v) || D.has_arc(v, u)) continue;
            uint64_t A = (1ULL << u) | (1ULL << v);
            uint64_t W = A | D.out[u] | D.out[v];
            uint64_t rem = full & ~W;
            uint64_t S = 0;
            for (int w = 0; w < D.n; ++w)
                if (((rem >> w) & 1ULL) && (D.in[w] & rem) == 0) S |= (1ULL << w);
            int nplus = __builtin_popcountll(W) - 2;
            int d2 = __builtin_popcountll(S) - nplus;
            if (d2 < min_delta2) { min_delta2 = d2; best_pair = {u, v}; }
        }
    }
    cout << "Min 2-seed Delta(A) = |S(A)| - |N^+(A)| = " << min_delta2
         << " at pair (" << best_pair.first << "," << best_pair.second << ")\n";
    return 0;
}
