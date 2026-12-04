#include <bits/stdc++.h>
using namespace std;

// Seeded SA from W20_allT and SBS(d) + explicit construction attempt for closed blocker cycle in T!
struct D3Info {
    bool valid;
    int bcov_viol;
    vector<int> S_ok, T;
    vector<uint64_t> M, B;
    bool has_closed_T_scc;
};

D3Info analyze_d3(int n, const vector<uint64_t>& out) {
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    vector<uint64_t> inn(n, 0), M(n, 0), n2(n, 0), B(n, 0);
    for (int u = 0; u < n; u++) {
        uint64_t o = out[u];
        while (o) { int v = __builtin_ctzll(o); o &= o - 1; inn[v] |= (1ULL << u); }
    }
    for (int u = 0; u < n; u++) {
        M[u] = all & ~(out[u] | inn[u] | (1ULL << u));
        if (__builtin_popcountll(M[u]) > 3) return {false, 999, {}, {}, {}, {}, false};
    }
    for (int u = 0; u < n; u++) {
        uint64_t mu = M[u];
        while (mu) {
            int x = __builtin_ctzll(mu); mu &= mu - 1;
            if (M[u] & M[x]) return {false, 999, {}, {}, {}, {}, false};
        }
    }
    for (int u = 0; u < n; u++) {
        uint64_t r = (1ULL << u) | out[u];
        uint64_t o = out[u];
        while (o) { int y = __builtin_ctzll(o); o &= o - 1; r |= out[y]; }
        n2[u] = r;
        B[u] = all & ~(r | M[u]);
    }
    int bcov = 0;
    for (int u = 0; u < n; u++) {
        uint64_t bu = B[u];
        while (bu) { int b = __builtin_ctzll(bu); bu &= bu - 1; if ((M[u] & inn[b]) == 0) bcov++; }
    }
    vector<int> S_ok, T;
    for (int u = 0; u < n; u++) {
        bool ok = false;
        if (M[u] == 0) ok = (B[u] == 0);
        else {
            vector<int> mq;
            uint64_t mu = M[u];
            while (mu) { int m = __builtin_ctzll(mu); mu &= mu - 1; if ((n2[u] | n2[m]) == all) mq.push_back(m); }
            for (int m : mq) if ((M[u] & ~((1ULL << m) | out[m])) == 0) ok = true;
            for (size_t i = 0; i < mq.size() && !ok; i++)
                for (size_t j = i + 1; j < mq.size() && !ok; j++)
                    if ((M[u] & ~((1ULL << mq[i]) | out[mq[i]] | (1ULL << mq[j]) | out[mq[j]])) == 0) ok = true;
        }
        if (ok) S_ok.push_back(u); else T.push_back(u);
    }
    uint64_t reach = 0;
    for (int s : S_ok) reach |= (1ULL << s);
    bool ch = true;
    while (ch) {
        ch = false;
        for (int u : T) if (!((reach >> u) & 1) && (B[u] & reach)) { reach |= (1ULL << u); ch = true; }
    }
    bool closed = false;
    for (int u : T) if (!((reach >> u) & 1)) closed = true;
    return {true, bcov, S_ok, T, M, B, closed};
}

// EXPLICIT ATTEMPT: Build a 7-vertex closed blocker SCC Cay(Z_7, {1, 2}) inside T!
// Wait: we have 7 vertices u_0..u_6 in T, each with M(u_i) = {a_i, b_i, c_i} (21 vertices).
// For each i in 0..6, we want B(u_i) = {u_{i+1}, u_{i+2}} (mod 7)!
// Check what arcs are required:
// 1. u_{i+1}, u_{i+2} -> u_i (so u_i -> u_{i+3}, u_{i+4} is wait: u_{i+1} -> u_i means step -1, -2!
//    In Z_7, if u_{i+1} -> u_i and u_{i+2} -> u_i, then u_i -> u_{i+5}, u_{i+6}! Wait: +1, +2 are IN-neighbors of u_i,
//    so -1 = +6 and -2 = +5 are OUT-neighbors of u_i, and what about +3 and +4?
//    If u_i -> u_{i+3}, then u_{i+3} -> u_{i+1} (since (i+1)-(i+3) = -2!), so u_i reaches u_{i+1} in 2 steps: u_i -> u_{i+3} -> u_{i+1}!!
//    CONTRADICTION!! Because u_{i+1} in B(u_i) FORBIDS u_i -> y -> u_{i+1}!!)
// WHOA!! CHECK THAT!!
// Let's check for ANY k-vertex closed blocker SCC with min out-degree >= 2!
// In Cay(Z_7, {1, 2}): u_i -> u_{i+3} gives 2-path to u_{i+1}; u_{i+3} -> u_i gives u_{i+3} -> u_i -> u_{i+6} (step +3 from i+3!).
// Let's test k = 7, 8, 9, 10, 11, 12 with a quick SAT/backtracking check for tournaments on T!
void check_closed_blocker_tournaments() {
    // Necessary condition for a closed blocker set C subseteq T (no exit from C):
    // In D*[C] (remember alpha(D*) <= 2, Delta(D_bar) <= 3, and every u in T ALREADY uses all 3 non-edges for M(u)!
    // Wait: M(u) can intersect C! Because non-edges inside T ARE allowed (W12_nonedgeT)!)
    // Let's first check when C is a TOURNAMENT (no non-edges inside C):
    // If b in B(u), then b -> u AND for all y in C, NOT (u -> y -> b), i.e., if u -> y then b -> y!
    // Equivalently, in D*[C]: b in B(u) => N^+_C[u] subseteq N^+_C(b)!!
    // WAIT A SECOND!! STOP EVERYTHING!!
    // READ THAT LINE AGAIN!!
    // IF b in B(u) AND C IS A TOURNAMENT (no non-edges between b and N^+_C(u)):
    // Then for EVERY y in N^+_C(u), y cannot beat b, so b MUST beat y!
    // AND b -> u, while u not-> u!
    // THEREFORE: N^+_C[u] subseteq N^+_C(b), WHICH MEANS |N^+_C(b)| >= |N^+_C(u)| + 1 (STRICTLY GREATER OUT-DEGREE IN C)!!
    // SO A TOURNAMENT CAN **NEVER** HAVE A BLOCKER CYCLE AT ALL!!
    // WAIT A SECOND!! WHAT IF THERE ARE NON-EDGES BETWEEN b AND N^+_C(u)?!
    // That's why 4-cycles of blockers WERE possible in Lane 132: b can have non-edges to N^+_C(u)!
    cout << "[Insight] Without non-edges between B(u) and N^+(u), |N^+(b)| > |N^+(u)| strictly, so NO blocker cycle can exist!\n";
}

// Let's build a W20_allT-based 4-cycle of blockers in T, where EVERY u in the 4-cycle has B(u) subseteq T!
// Wait: in a 4-cycle u0 -> u1 -> u2 -> u3 -> u0 (meaning u_{i+1} in B(u_i)):
// Each u_i in T has |B(u_i)| >= 2!
// Since no 2-cycle and no 3-cycle of blockers is possible (Lane 130 Lemma 2.2),
// in a 4-vertex set {u0, u1, u2, u3}, u0 can ONLY have u1 in B(u0) (u2 would give a 2-cycle or 3-cycle with u2->u3->u0!).
// Wait: u0 -> u1 -> u2 -> u3 -> u0 has u0 -> u2 -> u3 -> u0 = 3-cycle!
// So a 4-vertex set CANNOT have min blocker out-degree >= 2!
// What is the MINIMUM size of a digraph with min out-degree >= 2 and girth >= 4?
// Caccetta-Haggkvist for d=2: n >= 7! (For n=6, girth >= 4 and out-deg >= 2 is IMPOSSIBLE:
// if v has out-neighbors a, b, then a, b have >= 2 out-neighbors outside {v, a, b} -> wait: a->b is allowed,
// then b has 2 out-neighbors c, d outside {v, a, b}, and c, d can't go to v (3-cycle v->b->c->v) or b (2-cycle),
// so c, d can only go to {a, c, d} -> c<->d is 2-cycle, contradiction! So n >= 7!)
// Let's check if a 7-vertex digraph with min out-deg >= 2, girth >= 4 CAN be embedded as a closed T-SCC in alpha<=2, Delta<=3!
void test_min_closed_T_scc() {
    // Check Cay(Z_7, {1, 2}) with non-edges allowed (deg_ne <= 3 per vertex in C)!
    // Wait: if u in T has M(u) = C3, and u is in a closed T-SCC C:
    // Every vertex u in C has at most 3 non-neighbors TOTAL in V(D*)!
    // Suppose u0 in C has b in B(u0) cap C. For every y in N^+_C(u0), either b -> y OR y in M(b)!
    // Since b in T, |M(b)| = 3 and M(b) is a C3!
    // Check in C = Z_7 with B_C(i) = {i+1, i+2} (mod 7):
    // For each i, we need:
    //   (i+1) -> i and (i+2) -> i (so step -1 and -2 are arcs in D*[C], i.e. i -> i+5 and i -> i+6? No, i+1 -> i means i+5 -> i+4, etc., so step +5, +6 are arcs i -> i+5, i -> i+6!).
    //   Wait: if i -> i+5 and i+1 in B(i), then i+1 must NOT be beaten by i+5!
    //   Check the arc between (i+1) and (i+5): difference is +4 (or -3)!
    //   If (i+1) -> (i+5) (step +4), then (i+5) -> (i+2) (step +4) -> contradiction because i+2 in B(i) and i -> i+5 -> i+2!!
    //   So (i+5) -> (i+2) is FORBIDDEN, meaning step +4 CANNOT be an arc!
    //   AND (i+5) -> (i+1) (step +3) is FORBIDDEN because i -> i+5 -> i+1!
    //   SO BOTH STEP +3 AND STEP +4 MUST BE NON-EDGES!!
    //   WAIT A SECOND!!
    //   In Z_7, if step +3 and step +4 are BOTH non-edges, then for EVERY i in Z_7, {i+3, i+4} are non-neighbors of i!
    //   Check if {i, i+3, i+4} is a non-edge triangle?!
    //   (i+4) - (i+3) = +1 (which is an arc, NOT a non-edge)!
    //   Wait: M(i) = {i+3, i+4} (only 2 non-neighbors in C!!), leaving 1 non-neighbor outside C!
    //   HOLD EVERYTHING!! STOP!! CHECK IF THAT WORKS FOR Z_7!!
    //   Wait: in Z_7, arcs are step -1 (+6) and step -2 (+5):
    //   - i+1 -> i (step -1)
    //   - i+2 -> i (step -2)
    //   - {i, i+3} and {i, i+4} are NON-EDGES!
    //   Check 2-step reachability from i in Z_7:
    //   N^+(i) = {i-1, i-2} = {i+5, i+6}.
    //   N^+(i-1) = {i-2, i-3} = {i+4, i+5}.
    //   N^+(i-2) = {i-3, i-4} = {i+3, i+4}.
    //   So N^{++}[i] in Z_7 = {i, i-1, i-2, i-3, i-4} = {i, i+3, i+4, i+5, i+6}!
    //   Wait: i+3 and i+4 are in M(i), NOT in B(i)!
    //   And {i+1, i+2} are NOT in N^{++}[i] and NOT in M(i)!
    //   SO IN Z_7, B(i) = {i+1, i+2} EXACTLY!!
    //   AND CHECK M(i): {i+3, i+4} has arc (i+4) -> (i+3) (step -1)!
    //   We just need ONE MORE vertex m_i outside Z_7 so that M(i) = {i+3, i+4, m_i} is a 3-cycle:
    //   (i+4) -> (i+3) -> m_i -> (i+4)!!
    //   AND check B-covered-irreducibility for b = i+1 in B(i):
    //   Does M(i) = {i+3, i+4, m_i} have an arc INTO i+1?!
    //   (i+3) -> (i+1) is step -2!! YES!! (i+3) -> (i+1) IS ALREADY AN ARC!!
    //   Does M(i) have an arc INTO i+2?!
    //   (i+4) -> (i+2) is step -2!! YES!! (i+4) -> (i+2) IS ALREADY AN ARC!!
    //   AND does m_i fail to reach i+1 or i+2?
    //   Let's build this 14-vertex digraph RIGHT NOW and test if it is alpha<=2, Delta<=3, bcov=0 with CLOSED T-SCC = Z_7!!
    int n = 14; // 0..6 = C (Z_7), 7..13 = m_0..m_6
    vector<uint64_t> out(n, 0);
    // Non-edges: (i, (i+3)%7), (i, (i+4)%7), (i, 7+i)
    auto is_ne = [&](int u, int v) {
        if (u > v) swap(u, v);
        if (u < 7 && v < 7) {
            int d = (v - u) % 7;
            return (d == 3 || d == 4);
        }
        if (u < 7 && v >= 7) return (v - 7 == u);
        return false;
    };
    // Arcs in Z_7: step -1 and -2
    for (int i = 0; i < 7; i++) {
        out[(i + 1) % 7] |= (1ULL << i);
        out[(i + 2) % 7] |= (1ULL << i);
    }
    // 3-cycle on M(i) = {(i+4)%7, (i+3)%7, 7+i}: (i+4) -> (i+3) -> (7+i) -> (i+4)
    for (int i = 0; i < 7; i++) {
        out[(i + 3) % 7] |= (1ULL << (7 + i));
        out[7 + i] |= (1ULL << ((i + 4) % 7));
    }
    // Remaining arcs between 7+i and j in Z_7 (j != i, i+3, i+4):
    // We need:
    // - 7+i must NOT give i a 2-path to i+1 or i+2 (already safe since 7+i in M(i)!).
    // - i+1 and i+2 must NOT be reachable in 2 steps from (i+3), (i+4), or (7+i) so that |M_QK(i)| <= 1!
    //   Wait: (i+3) -> (i+1) directly! And (i+4) -> (i+2) directly!
    //   For (i+3) to NOT reach (i+2) in 2 steps: (i+2) -> (i+3) (already step -1), and (7+i) -> (i+2)? NO! We want (i+2) -> (7+i)!
    //   Wait: (i+3) -> (7+i), so if (7+i) -> (i+2) then (i+3) reaches (i+2) in 2 steps!
    //   So we MUST have (i+2) -> (7+i)!!
    //   Also (i+1) -> (7+i) so (i+3) doesn't... wait: (i+3) already beats (i+1). What about (i+4) reaching (i+1)?
    //   (i+4) -> (i+3) -> (i+1)!! WAIT A SECOND!!
    //   (i+4) ALREADY reaches (i+1) in 2 steps via (i+3), AND (i+4) -> (i+2) in 1 step!!
    //   SO (i+4) REACHES **BOTH** (i+1) AND (i+2) IN <= 2 STEPS!!
    //   Let's check if (i+4) is in M_QK(i): yes, (i+4) reaches ALL of B(i) = {i+1, i+2}!
    //   What about (i+3)? (i+3) reaches (i+1) in 1 step, and fails to reach (i+2) if (i+2) -> (7+i) and no other 2-path!
    //   What about (7+i)? (7+i) -> (i+4) -> (i+2) (2 steps!), and if (i+1) -> (7+i), does (7+i) reach (i+1) in 2 steps?
    //   (7+i) -> (i+4) -> (i+3) -> (i+1) is 3 steps!
    //   SO IF ONLY (i+4) IS IN M_QK(i), THEN |M_QK(i)| = 1, SO i IS IN **T**!!
    //   LET'S TEST THIS RIGHT NOW!!
    for (int i = 0; i < 7; i++) {
        // j in {i+1, i+2, i+5, i+6}
        out[(i + 1) % 7] |= (1ULL << (7 + i));
        out[(i + 2) % 7] |= (1ULL << (7 + i));
        out[(i + 5) % 7] |= (1ULL << (7 + i));
        out[(i + 6) % 7] |= (1ULL << (7 + i));
    }
    // Arcs inside {7..13}: make it a tournament (say circulant +1, +2, +3)
    for (int i = 0; i < 7; i++) {
        for (int s : {1, 2, 3}) {
            out[7 + i] |= (1ULL << (7 + (i + s) % 7));
        }
    }
    auto info = analyze_d3(n, out);
    cout << "[Z7 Closed T-SCC test, n=14] valid=" << info.valid << " bcov_viol=" << info.bcov_viol
         << " |T|=" << info.T.size() << " |S_ok|=" << info.S_ok.size()
         << " has_closed_T_scc=" << info.has_closed_T_scc << "\n";
    cout << "  T = "; for (int u : info.T) cout << u << " "; cout << "\n";
    for (int u : info.T) {
        cout << "  B(" << u << ") = ";
        for (int b = 0; b < n; b++) if ((info.B[u] >> b) & 1) cout << b << " ";
        cout << "\n";
    }
}

int main() {
    check_closed_blocker_tournaments();
    test_min_closed_T_scc();
    return 0;
}
