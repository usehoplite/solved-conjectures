#include <bits/stdc++.h>
using namespace std;

// Fast C++17 screen of Delta^- <= 3 SC digraphs for n=4,5,6,7
// testing Thm C + C-Swap-W + C-DigonW, and analyzing remaining escapers!

static inline int popc(int x) { return __builtin_popcount(x); }

bool is_sc(int n, const int* adj) {
    int all = (1 << n) - 1;
    // BFS from 0 in adj
    int vis = 1, q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        int nxt = adj[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    if (vis != all) return false;
    // BFS from 0 in reverse adj
    int rev[16] = {0};
    for (int u = 0; u < n; u++) {
        int m = adj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; rev[v] |= (1 << u); }
    }
    vis = 1; q = 1;
    while (q) {
        int u = __builtin_ctz(q); q &= q - 1;
        int nxt = rev[u] & ~vis;
        vis |= nxt; q |= nxt;
    }
    return vis == all;
}

// Compute reach_2(mask) in subgraph induced by sub_mask (or full graph if sub_mask = all)
static inline int reach2_in(int n, const int* adj, int mask, int sub) {
    int r1 = mask;
    int m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; r1 |= (adj[u] & sub); }
    int r2 = r1;
    m = r1 & ~mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; r2 |= (adj[u] & sub); }
    return r2;
}

static inline int nplus_in(const int* adj, int mask, int sub) {
    int res = 0;
    int m = mask;
    while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= (adj[u] & sub); }
    return res;
}

static inline bool is_indep(const int* adj, int mask) {
    int m = mask;
    while (m) {
        int u = __builtin_ctz(m); m &= m - 1;
        if (adj[u] & mask) return false;
    }
    return true;
}

// Enumerate all QKs of full graph D
vector<int> get_all_qks(int n, const int* adj) {
    int all = (1 << n) - 1;
    vector<int> qks;
    for (int mask = 1; mask <= all; mask++) {
        if (!is_indep(adj, mask)) continue;
        if (reach2_in(n, adj, mask, all) == all) qks.push_back(mask);
    }
    return qks;
}

bool has_two_disjoint_qks(int n, const int* adj) {
    auto qks = get_all_qks(n, adj);
    for (size_t i = 0; i < qks.size(); i++)
        for (size_t j = i + 1; j < qks.size(); j++)
            if ((qks[i] & qks[j]) == 0) return true;
    return false;
}

// Check if Thm C, C-Swap-W, or C-DigonW fires at vertex u in D
// Let's carefully implement the exact conditions:
// Given u in V(D):
//   H_u = D - N^+[u], where N^+[u] = {u} U N^+(u).
//   R(u) = sources of H_u = {x in H_u : N^-(x) cap V(H_u) == empty}.
//   (Notice R(u) is an independent set, possibly empty!)
//   Actually, in Thm C / C-Swap / C-Swap-W / C-DigonW:
//   We partition V(H_u) by removing R(u) or absorbing R(u) via S_0, S_1 in H_u:
//   Wait: let's check the exact definitions from Lane 188 Thm C, Lane 189 C-Swap, Lane 193 C-Swap-W & C-DigonW!
//
//   Let H_u = D - N^+[u]. Let R = R(u) = sources of H_u.
//   Note: if R == 0 (H_u is source-free):
//     Wait: if H_u is source-free (and non-empty), can we just take 1/2({u} U mu_1) + 1/2(mu_2)?
//     No, if u is not covered by N^+[mu_2], we need u covered! Wait: in H_u, no vertex has an arc to u? No, vertices in H_u CAN have arcs to u!
//     In Thm C (Lane 188): requires R(u) != empty (or in general, S_0, S_1 <= H_u):
//     Let's recall:
//     Thm C (Lane 188):
//       Let S_0 <= V(H_u) be an independent set with R(u) <= S_0 (actually S_0 = R(u) or S_0 >= R(u)),
//       wait: in Thm C, Branch 1 = {u} U S_0 U mu'_1 (on H_1 = H_u - N^+_{H_u}[S_0]?),
//       Branch 2 = S_1 U mu'_2 (on H_2 = H_u - N^+_{H_u}[S_1]?) where:
//       - In Thm C: R(u) is absorbed in Branch 1 by S_0 (R(u) <= S_0, wait: {u} U S_0 must be independent in D, so NO arcs between u and S_0, i.e. S_0 cap N^-(u) == empty!).
//         Wait: u is covered in Branch 1 (by u). To cover u in Branch 2, we need S_1 cap N^-(u) != empty? No, Pr[u in N^+[Q]] >= 1/2 ALREADY holds from Branch 1 alone (prob 1/2)!
//         And Pr[v in N^+[Q]] >= 1/2 for v in N^+(u) ALREADY holds from Branch 1 alone (since u -> v)!
//         And Pr[u in Q] <= 1/2 ALREADY holds since u not in Branch 2!
//         And Pr[v in Q] <= 1/2 for v in N^+(u) ALREADY holds if v not in Branch 2 (or at most one branch)!
//         WAIT: What about 2-reachability of Branch 2?!
//         Branch 2 = W U S_1 U mu'_2 must 2-reach u AND N^+(u) AND H_u!
//         - In Thm C: W = empty. S_1 <= V(H_u) is independent, disjoint from S_0,
//           such that S_1 2-reaches u and N^+(u) (e.g., some s in S_1 has s -> u, which 2-reaches u AND N^+(u)!!),
//           AND H_1 = H_u - N^+_{H_u}[S_0] is source-free, AND H_2 = H_u - N^+_{H_u}[S_1] is source-free!
//           Wait: also need Branch 1 = {u} U S_0 U mu'_1 independent in D (so S_0 cap N^-(u) == empty AND H_1 cap N^-(u) == empty? NO! If H_1 has a vertex v -> u, then {u} U mu'_1 wouldn't be independent!!).
//           AHA! Let's check that carefully!
//           If v in H_1 has v -> u, then u and v are adjacent, so {u} U mu'_1 is NOT independent!
//           So H_1 MUST NOT contain any vertex of N^-(u)! i.e., N^-(u) cap V(H_u) <= N^+_{H_u}[S_0]!!
//           AND for Branch 1 to be independent in D, no arc from S_0 to u, and no arc from H_1 to S_0 (wait: H_1 = H_u - N^+[S_0] can have arcs BACK into S_0! If x in H_1 has x -> s in S_0, then S_0 U mu'_1 is NOT independent!!).
//           So H_1 MUST be H_u - N_{H_u}[S_0] (closed UNDIRECTED neighborhood!), OR S_0 has no in-neighbors in H_u (which is AUTOMATIC when S_0 <= R(u)!! Because R(u) are SOURCES of H_u, so N^-_{H_u}(R(u)) == empty!!).
//
//   OH!! THAT'S WHY R(u) = SOURCES OF H_u IS SO SPECIAL!!
//   Let's check ALL FOUR theorems cleanly:
//   Let H_u = D - N^+[u], R = sources of H_u.
//   Let S_0, S_1 be disjoint independent subsets of H_u (typically S_0 U S_1 <= R or S_0 <= R, etc.):
//   Actually let's check the EXACT hypotheses of:
//   (1) Thm C (Lane 188):
//       Take u in V(D). Let H_u = D - N^+[u], R = sources(H_u).
//       Wait: in Thm C, Branch 1 = {u} U S_0 U mu'_1, Branch 2 = S_1 U mu'_2!
//       To guarantee independence of Branch 1 = {u} U S_0 U mu'_1:
//         - {u} U S_0 is independent <=> S_0 cap N^-(u) == empty.
//         - No arcs between {u} U S_0 and H_1: so H_1 = H_u - (N^-(u) U N_{H_u}[S_0])?
//           Wait: if we remove N^-(u) from H_1, how does Branch 1 2-reach N^-(u) cap H_u, AND how do we guarantee Pr[v in N^+[Q]] >= 1/2 for v in N^-(u) cap H_u?!
//           Wait: if v in N^-(u) cap H_u is in N^+_{H_u}(S_0), then S_0 covers v in Branch 1 (prob 1/2!) AND v is not in H_1!
//           That's why we require: N^-(u) cap V(H_u) <= N^+_{H_u}(S_0) (or N^+_{H_u}[S_0] - wait, S_0 cap N^-(u) == empty, so N^+_{H_u}(S_0))!
//         - What about arcs from H_1 to S_0? If S_0 <= R(u), then N^-_{H_u}(S_0) == empty, so NO vertex of H_1 has an arc to S_0!
//         - What about Branch 2 = S_1 U mu'_2?
//           - If S_1 <= R(u), then N^-_{H_u}(S_1) == empty, so NO vertex of H_2 = H_u - N^+_{H_u}[S_1] has an arc to S_1!
//           - Wait: in C-Swap (Lane 189), S_0 is NOT in R(u), instead R(u) <= N^+_{H_u}(S_0)?? No! Wait: R(u) has NO in-neighbors in H_u, so R(u) CANNOT be in N^+_{H_u}(S_0) unless R(u) <= S_0!!
//           HOLD ON! Let's re-read the exact C-Swap statement from Lane 193's prompt!
//           "New Theorem C-Swap: swapped 50/50 pushforward 1/2({u} U S_0 U mu_1) + 1/2(S_1 U mu_2) whenever R(u) <= N^+_{H_u}(S_0), R(u) cap S_1 != empty, and S_0 <= reach_2(S_1)"
//           WAIT A SECOND!! Look at "R(u) <= N^+_{H_u}(S_0)" — how can R(u) <= N^+_{H_u}(S_0) if R(u) are sources of H_u?!
//           AHA!! R(u) IS **NOT** sources of H_u!!
//           **R(u) = N^-(u) cap V(H_u)** (the non-digon in-neighbors of u, i.e. vertices in H_u with an arc to u)!!
//           OHHHHH!! OF COURSE!!
//           Let's verify that!!
//           In Lane 184/188/189:
//           - H_u = D - N^+[u].
//           - R(u) = {x in V(H_u) : x -> u} = N^-(u) \ N^+(u) (the strictly-in-neighbors of u, which are the vertices in H_u adjacent to u!).
//           - Because R(u) = N^-(u) \ N^+(u):
//             - A subset S_0 <= V(H_u) is independent from u iff S_0 cap R(u) == empty!
//             - If R(u) <= N^+_{H_u}(S_0), then S_0 covers R(u) in Branch 1, AND removing N_{H_u}[S_0] (or N^+_{H_u}[S_0]) from H_u removes ALL of R(u), so H_1 has NO arcs to u!!
//             - And if R(u) cap S_1 != empty, then some s in S_1 has s -> u, so S_1 2-reaches u AND N^+(u)!!

// Let's double check ALL conditions for Thm C, C-Swap, C-Swap-W, C-DigonW!
// Let H = H_u = D - N^+[u], R = R(u) = N^-(u) \ N^+[u] (all inside H).
//
// In **Thm C** (Lane 188):
//   S_0 = empty? No:
//   Branch 1 = {u} U mu_1 on H_1 = H - R(u) (needs H_1 source-free AND R(u) <= reach_2({u})? No, u doesn't 2-reach R(u)! Wait: if R(u) is covered by S_0 = empty, how is R(u) covered in Branch 1?! It's NOT, unless Branch 2 covers R(u) with prob 1, i.e., R(u) <= S_1 or N^+[S_1], which gives prob 1/2!)
//   YES!! In Thm C:
//   Let H_1 = H - N^-[R(u)]? No, let's check BOTH Branch 1 and Branch 2!
//   Let's check ALL 4 conditions for ANY 50/50 pushforward:
//     Branch 1 = A_1 U mu_1 (where mu_1 is a JointStrongSim dist on source-free H_1 <= V(D))
//     Branch 2 = A_2 U mu_2 (where mu_2 is a JointStrongSim dist on source-free H_2 <= V(D))
//   This is a VALID 50/50 JointStrongSim pushforward of D whenever:
//     (i)   A_1 is independent, A_2 is independent;
//     (ii)  H_1 is source-free (or empty) and H_1 cap N[A_1] == empty (so A_1 U Q_1 is ALWAYS independent!);
//     (iii) H_2 is source-free (or empty) and H_2 cap N[A_2] == empty (so A_2 U Q_2 is ALWAYS independent!);
//     (iv)  2-reachability:
//           Every v in V \ (H_1 U reach2(A_1)) is... wait: since Q_1 is a QK of H_1, Q_1 2-reaches H_1 (and maybe more),
//           so A_1 U Q_1 is guaranteed to 2-reach ALL of V if V \ H_1 <= reach2_D(A_1)!
//           (And similarly V \ H_2 <= reach2_D(A_2)!)
//     (v)   Membership <= 1/2 for every v in V:
//           - If v in A_1: prob <= 1/2 iff v not in A_2 and v not in H_2! (Wait: if v in A_1 and v in H_2, prob = 1/2 + 1/2 * Pr[v in Q_2] <= 3/4, TOO BIG! So A_1 cap (A_2 U H_2) == empty!)
//           - Symmetrically: A_2 cap (A_1 U H_1) == empty!
//           - If v in H_1 cap H_2: prob <= 1/2 * 1/2 + 1/2 * 1/2 = 1/2! ALWAYS OK!
//           - If v in H_1 \ (A_2 U H_2): prob <= 1/2 * 1/2 = 1/4 <= 1/2! OK!
//     (vi)  Coverage >= 1/2 for every v in V:
//           - If v in N^+[A_1] or v in N^+[A_2]: prob >= 1/2 ALREADY! OK!
//           - If v not in N^+[A_1] and v not in N^+[A_2]: then v MUST be in H_1 cap H_2! (So prob >= 1/2 * 1/2 + 1/2 * 1/2 = 1/2!)
//           (Wait: if v in H_1 \ N^+[A_2] and v not in H_2, prob is only 1/2 * 1/2 = 1/4 < 1/2! So V \ (N^+[A_1] U N^+[A_2]) <= H_1 cap H_2!)

// OH!! STOP AND STARE AT CONDITIONS (i)-(vi)!!
// THAT IS THE **EXACT, UNIVERSAL, NECESSARY & SUFFICIENT 50/50 TWO-BRANCH PUSHFORWARD CRITERION**!!
// Let's verify every single one of (i)-(vi)!
// Suppose A_1, A_2 <= V(D) are independent sets, and H_1, H_2 <= V(D) are source-free (possibly empty) induced subgraphs of D such that:
//   (1) H_1 <= V \ N[A_1],  H_2 <= V \ N[A_2]                  [Independence of A_i U Q_i]
//   (2) V \ H_1 <= reach2_D(A_1),  V \ H_2 <= reach2_D(A_2)    [2-reachability of A_i U Q_i]
//   (3) A_1 cap (A_2 U H_2) == 0,  A_2 cap (A_1 U H_1) == 0    [Pr[v in Q] <= 1/2]
//   (4) V \ (N^+[A_1] U N^+[A_2]) <= H_1 cap H_2               [Pr[v in N^+[Q]] >= 1/2]
//   (5) |H_1| < |V| and |H_2| < |V| (automatic if A_1 != 0 and A_2 != 0!)
//
// WAIT A SECOND!!
// Notice that (1) and (3) give the LARGEST POSSIBLE valid H_1, H_2 for a given pair (A_1, A_2):
//   H_1_max = V \ (N[A_1] U A_2)
//   H_2_max = V \ (N[A_2] U A_1)
// WAIT: is H_1 always a subset of H_1_max, and we ONLY need to check if we can choose source-free H_1 <= H_1_max and H_2 <= H_2_max satisfying (2) and (4)?!
// Look at (4): H_1 >= V \ (N^+[A_1] U N^+[A_2]) =: M_req!
// And look at (2): H_1 >= V \ reach2_D(A_1) =: U_1, and H_2 >= V \ reach2_D(A_2) =: U_2!
// So for ANY pair of disjoint independent sets (A_1, A_2):
//   H_1 must satisfy: (M_req U U_1) <= H_1 <= V \ (N[A_1] U A_2)
//   H_2 must satisfy: (M_req U U_2) <= H_2 <= V \ (N[A_2] U A_1)
//   AND H_1, H_2 must be source-free!
//
// Notice that for any subset S <= H_max, there is a UNIQUE LARGEST source-free induced subgraph core(H_max) obtained by iteratively deleting sources!
// So a valid source-free H_1 exists IFF (M_req U U_1) <= core(V \ (N[A_1] U A_2))!!
// (Because if ANY source-free H_1 <= H_1_max contains (M_req U U_1), then H_1 <= core(H_1_max)!)
//
// WHOA!! WHAT A CLEAN CHARACTERIZATION!!
// Let's check BOTH:
//   (A) Exact Lane 193 suite: Thm C + C-Swap-W + C-DigonW (where u in A_1, A_1 <= {u} U W U S_0, A_2 <= W' U S_1)
//   (B) General 50/50 Two-Branch Pushforward (arbitrary non-empty disjoint independent A_1, A_2)!

int sf_core(int n, const int* adj, int mask) {
    while (true) {
        int has_in = 0;
        int m = mask;
        while (m) {
            int u = __builtin_ctz(m); m &= m - 1;
            has_in |= (adj[u] & mask);
        }
        if (has_in == mask) return mask;
        mask = has_in;
    }
}

bool check_5050_pair(int n, const int* adj, int A1, int A2) {
    if (A1 == 0 || A2 == 0) return false;
    if (A1 & A2) return false;
    if (!is_indep(adj, A1) || !is_indep(adj, A2)) return false;
    int all = (1 << n) - 1;
    // compute N[A1], N^+[A1], reach2(A1) and same for A2
    int rev[16] = {0};
    for (int u = 0; u < n; u++) {
        int m = adj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; rev[v] |= (1 << u); }
    }
    auto get_N = [&](int A) {
        int res = A, m = A;
        while (m) { int u = __builtin_ctz(m); m &= m - 1; res |= adj[u] | rev[u]; }
        return res;
    };
    int Np1 = A1 | nplus_in(adj, A1, all);
    int Np2 = A2 | nplus_in(adj, A2, all);
    int N1 = get_N(A1);
    int N2 = get_N(A2);
    int r2_1 = reach2_in(n, adj, A1, all);
    int r2_2 = reach2_in(n, adj, A2, all);

    int M_req = all & ~(Np1 | Np2);
    int U1 = all & ~r2_1;
    int U2 = all & ~r2_2;
    int H1_max = all & ~(N1 | A2);
    int H2_max = all & ~(N2 | A1);

    int req1 = M_req | U1;
    int req2 = M_req | U2;
    if ((req1 & ~H1_max) || (req2 & ~H2_max)) return false;
    int c1 = sf_core(n, adj, H1_max);
    if (req1 & ~c1) return false;
    int c2 = sf_core(n, adj, H2_max);
    if (req2 & ~c2) return false;
    return true;
}

// Check Lane 193's specific Thm C + C-Swap-W + C-DigonW:
// All of them have u in V, and either:
//   - Thm C / C-Swap / C-Swap-W: A1 = {u} U S0 (S0 <= H_u), A2 = W U S1 (W <= N^+(u), S1 <= H_u)
//   - C-DigonW: A1 = W U S0 (W <= N^+(u) with digon w<->u?), A2 = {u} U S1? Wait: in C-DigonW, Branch 1 = W U S0 U mu'_1 where W has digon w<->u, so u in N^+[W]! And Branch 2 = {u} U S1 U mu'_2!
// Notice that in ALL of Thm C, C-Swap, C-Swap-W, C-DigonW:
//   One branch contains {u} U S_a (with S_a <= H_u), and the other branch contains W U S_b (with W <= N^+(u), S_b <= H_u)!
//   Wait: in C-Swap-W, S_0 <= H_u, S_1 <= H_u, W <= N^+(u), A1 = {u} U S_0, A2 = W U S_1!
//   In C-DigonW, A1 = W U S_0 (with w<->u), A2 = {u} U S_1 (or vice versa, since 50/50 is symmetric in A1, A2!).
//   WAIT: what about u NOT in A1 and u NOT in A2 (general 50/50)?
//   Wait: in C-Swap-W, A1 = {u} U S_0, A2 = W U S_1 is ALREADY a subset of "general 50/50 with A1 containing some u, A1 \ {u} <= H_u, A2 <= N^+(u) U H_u"!
//   Wait: since A1 is independent and contains u, A1 \ {u} CANNOT contain N^+(u) or N^-(u), so A1 \ {u} <= H_u AUTOMATICALLY!
//   AND A2 is disjoint from {u}, so A2 <= N^+(u) U H_u AUTOMATICALLY!
//   WAIT A SECOND!! That means ANY valid 50/50 pair (A1, A2) where u in A1 is ALREADY of the form A1 = {u} U S_0 (S_0 <= H_u), A2 = W U S_1 (W <= N^+(u), S_1 <= H_u)!!
//   Wait: let's check if Lane 193's Thm C + C-Swap-W + C-DigonW restricts S_0, S_1 further (e.g. |S_0|, |S_1| or S_1 cap R(u) != 0)!
//   Let's test BOTH:
//     (1) Strict Lane 193 (Thm C + C-Swap-W + C-DigonW as stated with R(u) conditions)
//     (2) Full General 50/50 Two-Branch Pushforward (any disjoint non-empty indep A1, A2)!

bool check_general_5050(int n, const int* adj) {
    int all = (1 << n) - 1;
    vector<int> indeps;
    for (int m = 1; m <= all; m++)
        if (is_indep(adj, m)) indeps.push_back(m);
    for (size_t i = 0; i < indeps.size(); i++)
        for (size_t j = i + 1; j < indeps.size(); j++)
            if ((indeps[i] & indeps[j]) == 0 && check_5050_pair(n, adj, indeps[i], indeps[j]))
                return true;
    return false;
}

// Check if strict Lane 193 (A1={u} U S0, A2=W U S1 with S0, S1 <= H_u, W <= N^+(u))
// Wait: in check_general_5050, EVERY pair (A1, A2) has SOME u in A1!
// So if check_general_5050 is TRUE, then picking any u in A1 automatically puts A1 = {u} U S0 (S0 <= H_u) and A2 = W U S1 (W <= N^+(u), S1 <= H_u)!
// Let's verify how many n=4,5,6,7 Delta^-<=3 SC digraphs escape check_general_5050!

int main() {
    // 1. Exhaustive n=4 ALL SC digraphs (Delta^- <= 3 is ALL n=4 digraphs!)
    {
        int n = 4;
        int total_sc = 0, esc_5050 = 0, esc_5050_2dqk = 0;
        vector<array<int,4>> esc_examples;
        // 12 directed edges -> 4096 digraphs
        int pairs[12][2], idx = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (i != j) { pairs[idx][0] = i; pairs[idx][1] = j; idx++; }
        for (int mask = 0; mask < (1 << 12); mask++) {
            int adj[4] = {0,0,0,0};
            for (int e = 0; e < 12; e++)
                if ((mask >> e) & 1) adj[pairs[e][0]] |= (1 << pairs[e][1]);
            if (!is_sc(n, adj)) continue;
            total_sc++;
            if (!check_general_5050(n, adj)) {
                esc_5050++;
                if (has_two_disjoint_qks(n, adj)) esc_5050_2dqk++;
                if (esc_examples.size() < 5) esc_examples.push_back({adj[0],adj[1],adj[2],adj[3]});
            }
        }
        cout << "n=4 EXHAUSTIVE ALL SC: total=" << total_sc
             << " esc_general_5050=" << esc_5050
             << " (of which 2-disj-QK=" << esc_5050_2dqk << ")\n";
        for (auto &ex : esc_examples) {
            cout << "  n=4 esc: [" << ex[0] << "," << ex[1] << "," << ex[2] << "," << ex[3] << "]\n";
        }
    }

    // 2. Random sampling for n=5, 6, 7 Delta^- <= 3 SC digraphs
    mt19937 rng(196);
    for (int n : {5, 6, 7}) {
        int target = (n == 5 ? 4000 : (n == 6 ? 3000 : 1500));
        int sc_cnt = 0, esc_5050 = 0, esc_2dqk = 0;
        int esc_dmin1 = 0, esc_dmin2 = 0, esc_dmin3 = 0;
        int esc_has_digon = 0, esc_ori = 0;
        vector<vector<int>> samples;
        int attempts = 0;
        while (sc_cnt < target && attempts < 2000000) {
            attempts++;
            int adj[8] = {0};
            // Generate random digraph with in-degree in {1,2,3} for each vertex
            for (int v = 0; v < n; v++) {
                int din = 1 + (rng() % 3); // 1, 2, or 3
                int chosen = 0;
                for (int k = 0; k < din; k++) {
                    int u = rng() % (n - 1);
                    if (u >= v) u++;
                    if ((chosen >> u) & 1) { k--; continue; }
                    chosen |= (1 << u);
                    adj[u] |= (1 << v);
                }
            }
            if (!is_sc(n, adj)) continue;
            sc_cnt++;
            if (!check_general_5050(n, adj)) {
                esc_5050++;
                if (has_two_disjoint_qks(n, adj)) esc_2dqk++;
                // check min in-degree & digons
                int dmin = n;
                bool dig = false;
                for (int v = 0; v < n; v++) {
                    int din = 0;
                    for (int u = 0; u < n; u++) {
                        if ((adj[u] >> v) & 1) {
                            din++;
                            if ((adj[v] >> u) & 1) dig = true;
                        }
                    }
                    dmin = min(dmin, din);
                }
                if (dmin == 1) esc_dmin1++;
                else if (dmin == 2) esc_dmin2++;
                else esc_dmin3++;
                if (dig) esc_has_digon++; else esc_ori++;
                if (samples.size() < 5) {
                    vector<int> a(adj, adj + n);
                    samples.push_back(a);
                }
            }
        }
        cout << "n=" << n << " Delta^-<=3 SC: sc=" << sc_cnt
             << " esc_general_5050=" << esc_5050 << " (" << fixed << setprecision(3) << (100.0 * esc_5050 / sc_cnt) << "%)"
             << " | 2-disj-QK=" << esc_2dqk << "/" << esc_5050
             << " | dmin(1/2/3)=" << esc_dmin1 << "/" << esc_dmin2 << "/" << esc_dmin3
             << " | dig/ori=" << esc_has_digon << "/" << esc_ori << "\n";
        for (auto &s : samples) {
            cout << "  esc: [";
            for (int i = 0; i < n; i++) cout << s[i] << (i+1<n?",":"");
            cout << "]\n";
        }
    }
    return 0;
}
