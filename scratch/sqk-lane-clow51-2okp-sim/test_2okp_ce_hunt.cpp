#include <bits/stdc++.h>
using namespace std;

struct Digraph {
    int n;
    vector<uint64_t> out, in;
    Digraph(int n = 0) : n(n), out(n, 0), in(n, 0) {}
    void add_arc(int u, int v) {
        if (u == v) return;
        out[u] |= (1ULL << v);
        in[v] |= (1ULL << u);
    }
    void del_arc(int u, int v) {
        out[u] &= ~(1ULL << v);
        in[v] &= ~(1ULL << u);
    }
};

uint64_t nplus(const Digraph& D, uint64_t Q) {
    uint64_t res = 0;
    for (uint64_t q = Q; q; q &= q - 1) res |= D.out[__builtin_ctzll(q)];
    return res;
}

void enum_qks_rec(const Digraph& D, int idx, uint64_t cur, uint64_t blocked, vector<uint64_t>& out_qks) {
    if (idx == D.n) {
        uint64_t n1 = nplus(D, cur);
        uint64_t n2 = nplus(D, n1);
        uint64_t all = (1ULL << D.n) - 1ULL;
        if (((cur | n1 | n2) & all) == all) out_qks.push_back(cur);
        return;
    }
    enum_qks_rec(D, idx + 1, cur, blocked, out_qks);
    if (!((blocked >> idx) & 1ULL)) {
        enum_qks_rec(D, idx + 1, cur | (1ULL << idx), blocked | D.out[idx] | D.in[idx] | (1ULL << idx), out_qks);
    }
}

void check_digraph(const string& name, const Digraph& D) {
    for (int u = 0; u < D.n; ++u) {
        if (D.in[u] == 0) { cout << name << ": NOT source-free (u=" << u << ")\n"; return; }
    }
    vector<uint64_t> qks;
    enum_qks_rec(D, 0, 0, 0, qks);
    uint64_t all = (1ULL << D.n) - 1ULL;
    int pairs = 0, disj = 0, max_cov = 0;
    for (size_t i = 0; i < qks.size(); ++i) {
        uint64_t ci = qks[i] | nplus(D, qks[i]);
        for (size_t j = i + 1; j < qks.size(); ++j) {
            if ((qks[i] & qks[j]) == 0) {
                disj++;
                uint64_t u = ci | qks[j] | nplus(D, qks[j]);
                if (u == all) pairs++;
                max_cov = max(max_cov, (int)__builtin_popcountll(u));
            }
        }
    }
    cout << name << " (n=" << D.n << "): #QKs=" << qks.size()
         << " disj_pairs=" << disj << " disj_cover_pairs=" << pairs
         << " max_disj_cov=" << max_cov << "/" << D.n << "\n";
}

// Test if D is 2-acyclic (partition into 2 DAGs) by exact subset DP (n <= 18)
bool is_2_acyclic(const Digraph& D) {
    int n = D.n;
    int N = 1 << n;
    vector<uint8_t> dag(N, 0);
    dag[0] = 1;
    for (int mask = 1; mask < N; ++mask) {
        // A mask is a DAG iff it has a sink (or source) in mask whose removal is a DAG
        for (int u = 0; u < n; ++u) {
            if (((mask >> u) & 1) && (D.out[u] & mask) == 0) {
                if (dag[mask ^ (1 << u)]) { dag[mask] = 1; break; }
            }
        }
    }
    int all = N - 1;
    for (int mask = 0; mask < N; ++mask) {
        if (dag[mask] && dag[all ^ mask]) return true;
    }
    return false;
}

int main() {
    // Construction 1: C_3 (0->1->2->0) + helpers h_0,h_1,h_2 (3,4,5) + w (6)
    // 0->3, 1->4, 2->5; 3,4,5 -> 6; 6 -> 0,1,2? Wait: if 6 -> {0,1,2}, then {6} is a QK!
    // Instead make 3,4,5 a C_3 or tournament, or make 3 copies of w (6,7,8)!
    {
        // C_3 (0,1,2) + helpers (3,4,5) + sinks/targets (6,7,8)
        // 0->1->2->0; i -> i+3; (i+3) -> 6,7,8; 6,7,8 -> ?
        // Make 6,7,8 a C_3: 6->7->8->6!
        // Wait: is that 2-acyclic?
        // A1 = {0,1, 3,4, 6,7}, A2 = {2, 5, 8} -> check if A1 and A2 are acyclic!
        // In A1: 0->1, 0->3, 1->4, 3->6,7, 4->6,7, 6->7 -> ACYCLIC!!
        // In A2: 2->5->8 -> ACYCLIC!!
        // OMG!! IT IS 2-ACYCLIC!!
        Digraph D(9);
        for (int i = 0; i < 3; ++i) {
            D.add_arc(i, (i + 1) % 3);
            D.add_arc(i, 3 + i);
            D.add_arc(6 + i, 6 + (i + 1) % 3);
            for (int j = 0; j < 3; ++j) D.add_arc(3 + i, 6 + j);
        }
        cout << "C3_H3_C3 is_2_acyclic=" << is_2_acyclic(D) << "\n";
        check_digraph("C3_H3_C3", D);
    }

    // Construction 2: What if 3,4,5 ALSO beat each other, or we have T_5 -> H_5 -> C_3?
    {
        // C_3 (0,1,2) -> H_3 (3,4,5) -> C_3 (6,7,8) with 0,1,2 -> 3,4,5 (each i -> 3+i and 3+(i+1)%3? No)
        // Wait: in C3_H3_C3, {0, 6} is a QK? 0->1->2, 0->3->6,7,8, so {0} IS a QK, and {0, 6} is independent!
        // Wait: N+[0] = {0, 1, 3}, N+[1] = {1, 2, 4}.
        // What about {0, 6} and {1, 7}? N+[{0,6}] u N+[{1,7}] = {0,1,3,6,7} u {1,2,4,7,8} = MISSES 5!!
        // WHAT ABOUT {0, 4, 6}? 4 -> 6, not independent!
        // WHAT ABOUT {0, 4, 5}? 0->1->2, 4->6,7,8, 5->6,7,8 -> YES, {0, 4, 5} IS A QK!
        // To KILL {0, 4, 5}, add 3->4->5->3 (a C_3 on helpers)!
        // Check 2-acyclic: A1={0,1, 3,4, 6,7}, A2={2, 5, 8} -> STILL 2-ACYCLIC!!
        Digraph D(9);
        for (int i = 0; i < 3; ++i) {
            D.add_arc(i, (i + 1) % 3);
            D.add_arc(i, 3 + i);
            D.add_arc(3 + i, 3 + (i + 1) % 3);
            D.add_arc(6 + i, 6 + (i + 1) % 3);
            for (int j = 0; j < 3; ++j) D.add_arc(3 + i, 6 + j);
        }
        cout << "C3_C3_C3 is_2_acyclic=" << is_2_acyclic(D) << "\n";
        check_digraph("C3_C3_C3", D);
    }

    // Construction 3: C_3 (0,1,2) -> C_3 (3,4,5) -> C_3 (6,7,8) with 0->3, 1->4, 2->5, AND 3->6,7,8, etc.,
    // PLUS 6,7,8 -> 0,1,2? No, keep it 2-acyclic:
    // What if we have 4 layers of C_3 (n=12): L0 -> L1 -> L2 -> L3?
    // Still 2-acyclic: A1 = {0,1} from each layer, A2 = {2} from each layer!!
    // WAIT A SECOND!!
    // In C3_C3_C3: Q1={0, 4}? No, 0->1, 4->6,7,8, so N+[{0,4}]={0,1,3,4,6,7,8} (misses 2,5)!
    // Q2={1, 5}? N+[{1,5}]={1,2,4,5,6,7,8} -> union = ALL!
    // To prevent {0, 4} from covering {6,7,8}: make 3,4,5 NOT all point to 6,7,8 — make 3->6, 4->7, 5->8?
    // No, then 0 doesn't 2-dominate 7,8!
    // WAIT: make L2 = T_5 or K_3? No!
    // Let's test C3_C3_C3_C3 (n=12) and variations!
    {
        // 3 layers of C_3, plus for each i in L0: i -> L1[i], L1[i] -> all L2,
        // AND add a 4th layer L3 (9,10,11) with L2[i] -> all L3!
        Digraph D(12);
        for (int L = 0; L < 4; ++L)
            for (int i = 0; i < 3; ++i)
                D.add_arc(3*L + i, 3*L + (i + 1) % 3);
        for (int i = 0; i < 3; ++i) {
            D.add_arc(i, 3 + i);
            for (int j = 0; j < 3; ++j) {
                D.add_arc(3 + i, 6 + j);
                D.add_arc(6 + i, 9 + j);
            }
        }
        cout << "4xC3_chain is_2_acyclic=" << is_2_acyclic(D) << "\n";
        check_digraph("4xC3_chain", D);
    }

    // Construction 4: Exhaustive check of ALL 2-acyclic orientations of C_3 x ... or random sparse/dense 2-acyclic on n=10..15
    // Specifically: what if we have a C_3 (0,1,2) and EVERY pair {0,1}, {1,2}, {2,0} has a private vertex
    // ONLY 1-dominated by the third, and 2-dominated by all three?
    // Even better: let's test n=9, 10, 11, 12 with 2-acyclic where A1 has 2 vertices per C_3 and A2 has 1!
    // Wait: what if we take a 3-cycle C_3 = (0,1,2) and attach a 2-OKP gadget so {0}, {1}, {2} are the ONLY QKs?!
    // HOW can {0}, {1}, {2} be the ONLY QKs of D?!
    // Add a COMPLETE bipartite arc from {0,1,2} to V\{0,1,2}? No, then N+[0] covers all!
    // Instead: {0,1,2} is a C_3; every v in V\{0,1,2} is dominated by {0,1,2} at dist <= 2,
    // AND every v in V\{0,1,2} has NO path of length <= 2 to {0,1,2} (so {0,1,2} is a source component)!
    // THEN EVERY QK OF D MUST CONTAIN A VERTEX OF {0,1,2} (specifically, EXACTLY ONE of 0, 1, 2)!
    // Now take V \ {0,1,2} = B, with NO arcs from B to {0,1,2}!
    // Let B = H (helpers, 3 vertices: 3,4,5) u W (targets, k vertices)!
    // 0->3, 1->4, 2->5 (and 3->4->5->3, or NO arcs in H? Wait: if 3->4->5->3, then {0, 4} is STILL a QK!).
    // To prevent 4 from being in a QK with 0: add 0 -> 4? Then 4 in N+[0]!
    // WAIT A SECOND!!
    // If 0->3, 0->4, 1->4, 1->5, 2->5, 2->3? Then 0,1 together cover {3,4,5}!
    // To prevent {0, 4} from being independent, 0->4 OR 4->0.
    // If 4->0 (back-arc!), then {0, 4} is NOT independent!!
    // CHECK THAT!!
    // 0->1->2->0; 0->3, 1->4, 2->5; AND 4->0, 5->1, 3->2!!
    // Wait: is that 2-acyclic?! Check: {0,1,3,4} has 0->1->4->0 (3-cycle!).
    // What about A1 = {0, 3, 5}, A2 = {1, 2, 4}?!
    // In A1: 0->3, 5->? (no 5->0), 3->? (no 3->5) -> ACYCLIC!!
    // In A2: 1->2, 1->4, 4->? (no 4->1,2) -> ACYCLIC!!
    // OMG!! NOW ADD TARGETS W = {6, 7, 8} WITH 3->6,7,8; 4->6,7,8; 5->6,7,8; 6->7->8->6!
    // Wait: if 3->6,7,8, then 6,7,8 are NOT in N+[0] u N+[1] u N+[2]!!
    // TEST THIS RIGHT NOW!!
    {
        Digraph D(9);
        // C3: 0->1->2->0
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        // Helpers 3,4,5: 0->3, 1->4, 2->5; back-arcs 4->0, 5->1, 3->2; plus 3->4->5->3? No, check without first
        D.add_arc(0, 3); D.add_arc(1, 4); D.add_arc(2, 5);
        D.add_arc(4, 0); D.add_arc(5, 1); D.add_arc(3, 2);
        // Targets 6,7,8: 6->7->8->6, and 3,4,5 -> 6,7,8
        D.add_arc(6, 7); D.add_arc(7, 8); D.add_arc(8, 6);
        for (int i = 3; i <= 5; ++i)
            for (int j = 6; j <= 8; ++j)
                D.add_arc(i, j);
        cout << "C3_BackH3_C3 is_2_acyclic=" << is_2_acyclic(D) << "\n";
        check_digraph("C3_BackH3_C3", D);
    }
    // Same with 6,7,8 -> 3,4,5? No, make 6,7,8 a single C_3 and add 5->0?
    // Wait: in C3_BackH3_C3, {0, 5} is independent (since 0->3, 4->0, 5->1)!
    // To kill {0, 5} too: add 5->0 (so EVERY helper 4,5 blocks 0, wait: 3<-0, 4->0, 5->0)!
    // Let's test ALL subsets of arcs between {0,1,2} and {3,4,5} with targets {6,7,8}!
    {
        Digraph D(9);
        D.add_arc(0, 1); D.add_arc(1, 2); D.add_arc(2, 0);
        D.add_arc(0, 3); D.add_arc(1, 4); D.add_arc(2, 5);
        D.add_arc(4, 0); D.add_arc(5, 0);
        D.add_arc(5, 1); D.add_arc(3, 1);
        D.add_arc(3, 2); D.add_arc(4, 2);
        D.add_arc(6, 7); D.add_arc(7, 8); D.add_arc(8, 6);
        for (int i = 3; i <= 5; ++i)
            for (int j = 6; j <= 8; ++j)
                D.add_arc(i, j);
        cout << "C3_AllBackH3_C3 is_2_acyclic=" << is_2_acyclic(D) << "\n";
        check_digraph("C3_AllBackH3_C3", D);
    }
    return 0;
}
