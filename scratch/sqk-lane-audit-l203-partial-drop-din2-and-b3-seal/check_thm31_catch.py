from fractions import Fraction
from check_k2k1_thm31 import kings, unreached, alpha_le_2, is_sf, all_qks
from check_k2k1_exact_lp import solve_jss_exact

def build_candidate():
    # Vertices:
    # 0, 1, 2 = B (K2+K1: 0 non-adj 1,2; 1->2)
    # 3, 4, 5 = A1 (C3 tournament: 3->4->5->3), all in K_P
    # 6 = z1 in U(0) cap U(1) cap K
    # 7 = v* in U(2) cap K (heavy vertex in M, m(7) = 1, m(M) = 1)
    # Let's check constraints:
    # - 0 non-adj 1, 2
    # - 1 -> 2
    # - A1 = {3,4,5}: 3->4->5->3, A1 -> 0, A1 -> z1 (6), 2 -> A1 (so 2->x->z1->2 is 3-cycle!)
    # - z1 (6) -> {0, 1, 2}
    # - z1 in U(0) cap U(1): so 0->A1 is forbidden (we have A1->0), 1->A1 is forbidden (so A1->1!), 0->6, 1->6 forbidden, 2->6 forbidden.
    # - v* (7) in U(2): so 2 not-> 7, and for every x in N^+(2) (which is A1), x not-> 7!
    #   To keep alpha<=2 and K\{7}<=N[2]: put 7 -> 2? Or 7 non-adj 2 (Wait: if 7 non-adj 2, {2,7} is QK containing 7, which is heavy!).
    #   Put 7 -> A1 (so 7 reaches A1 -> 0, 1, 6, and 7->2 or 7->1->2, so 7 is a king!).
    #   Put 6 -> 7 (so z1=6 reaches 7 in 1 step! Wait: then 2->A1->6->7 is dist 3, so 7 in U(2) STILL holds!).
    #   Wait: if 6 -> 7, then 6 is in N^-(7)! What about 1 -> 7? No, 1->2, if 1->7 that's fine; wait: we want 0, 1, 2 in B (not kings)!
    #   - 0: N^+(0) = ? Need 0 to be source-free (A1 -> 0, 6 -> 0). What is N^+(0)?
    #     0 cannot reach 6 in <=2 steps! If N^+(0) = {7} (0 -> 7), then 0->7->A1,2 (2-reaches A1,2,7, misses 1 and 6!).
    #     WAIT: if 0 -> 7 and 7 -> 2, does 0->7->2 reach 6? No! Does 0 reach 6? 0->7->A1->6 is dist 3! So 6 in U(0)!
    #     Wait: if 0 -> 7 and 7 -> 1, then 0->7->1, still misses 6!
    #   - 1: N^+(1) = {2}. Since 1->2->A1, 1 reaches {1,2,3,4,5}, misses {0, 6, 7}! So 6 in U(1) AND 7 in U(1)!
    #   - 2: N^+(2) = {3,4,5}. Since A1 -> {0,1,6}, 2 reaches {2,3,4,5,0,1,6}, misses ONLY {7}! So U(2) = {7} EXACT!
    #   - Check kings:
    #     - 3,4,5: each reaches A1 in <=2, reaches 0,1,6 in 1, reaches 2 via 1->2 or 6->2, reaches 7 via 6->7! ALL 3,4,5 are KINGS!
    #     - 6: reaches 0,1,2,7 in 1, reaches A1 via 2->A1 or 7->A1! 6 is a KING!
    #     - 7: reaches A1,1,2 in 1, reaches 0,6 via A1! 7 is a KING!
    n = 8
    adj = [0] * n
    def add(u, v):
        adj[u] |= (1 << v)
    add(1, 2)
    # A1 = {3, 4, 5} C3
    add(3, 4); add(4, 5); add(5, 3)
    for x in [3, 4, 5]:
        add(x, 0)
        add(x, 1)
        add(x, 6)
        add(2, x)
        add(7, x)
    # z1 = 6
    add(6, 0); add(6, 1); add(6, 2); add(6, 7)
    # 0 -> 7
    add(0, 7)
    # 7 -> 1, 7 -> 2
    add(7, 1); add(7, 2)
    # Wait: check alpha<=2! Non-edges: {0,1}, {0,2}. Are ALL other pairs adjacent?!
    # 0 adj to 3,4,5,6,7. 1 adj to 2,3,4,5,6,7. 2 adj to 1,3,4,5,6,7. 3,4,5,6,7 is a tournament!
    # YES!! ONLY non-edges in the ENTIRE graph are {0,1} and {0,2}!! So alpha(D) = 2!!
    print("Candidate D8:")
    print("  is_sf:", is_sf(n, adj))
    print("  alpha<=2:", alpha_le_2(n, adj))
    ks = kings(n, adj)
    print("  K(D):", ks)
    for b in [0, 1, 2]:
        print(f"  U({b}):", unreached(n, adj, b))
    qks = all_qks(n, adj)
    print("  ALL QKs of D8:", qks)
    # Check JSS on D8
    t_star = solve_jss_exact(n, adj, qks)
    print("  Exact JSS t* on D8:", t_star)

    # Now check weights p, m with:
    # P = {0, 2, 3, 4, 5} (note: 1 not even needed, or p(1)=eps), M = {7} (m(7)=1)
    # Wait: in K2+K1 remaining subcase, 1 in P too: set p(1)=eps, p(0)=eps, p(2)=1/2 - 3*eps, p(3)=p(4)=p(5)=(1/2 + eps)/3!
    # Wait: what QKs avoid v*=7?!
    qks_no7 = [q for q in qks if 7 not in q]
    print("  v*-avoiding QKs (avoiding 7):", qks_no7)
    # Check if there is ANY v*-avoiding QK that beats 1/2*p(P) - 1/2*m(M) on P = {0,1,2,3,4,5}, M = {7}!
    # Wait: m(M) = m(7) can be ANYTHING! If m(7) = 100 (or just m(7) = 0? No, if m(7) = 100, then 1/2*p(P) - 1/2*m(M) is NEGATIVE,
    # so EVERY 7-avoiding QK trivially beats it!!).
    # OH!! HAHAHA!! LOOK AT THE RHS OF FARKAS:
    #   p(N^+[Q]) - m(Q) < (1/2) p(P) - (1/2) m(M)!!
    # If m(M) > 0, then ANY Q with m(Q) = 0 ONLY needs p(N^+[Q]) >= (1/2) p(P) - (1/2) m(M)!!
    # Wait: what if m(7) is SMALL (say m(7) = eps, m(M) = eps)? Then for Q = {7}, m(Q) = eps,
    # so p(N^+[7]) - eps < (1/2) p(P) - (1/2) eps => p(N^+[7]) < (1/2) p(P) + (1/2) eps!
    # Let's check p(N^+[7]) on D8!
    # N^+[7] = {7, 1, 2, 3, 4, 5} = ALL OF P'!!
    # So p(N^+[7]) = p(P') = 1 - eps >> 1/2 + eps/2!!
    # Let's check by exact LP if ANY (p, m) exists that fails ONLY using QKs of D8 (no, JSS t* >= 1/2 means NO such (p,m) exists),
    # AND check what happens if we restrict to {3},{4},{5},{6},{7} (all kings) vs {3},{4},{5},{6} (7-avoiding)!
    p = {0: Fraction(1, 100), 1: Fraction(1, 100), 2: Fraction(47, 100),
         3: Fraction(17, 100), 4: Fraction(17, 100), 5: Fraction(17, 100), 6: Fraction(0), 7: Fraction(0)}
    m_val = Fraction(1, 100)  # m(7) = 1/100, m(M) = 1/100
    rhs = Fraction(1, 2) * sum(p.values()) - Fraction(1, 2) * m_val
    print(f"  Test weights: p(P)={sum(p.values())}, m(7)={m_val}, Farkas RHS={rhs}")
    for q in qks:
        cov = set()
        for u in q:
            cov.add(u)
            for v in range(n):
                if (adj[u] >> v) & 1:
                    cov.add(v)
        score = sum(p[v] for v in cov) - (m_val if 7 in q else Fraction(0))
        print(f"    Q={q}: p(N^+[Q])={sum(p[v] for v in cov)}, m(Q)={m_val if 7 in q else 0}, score={score} {'>= RHS!' if score >= rhs else '< RHS'}")

if __name__ == "__main__":
    build_candidate()
