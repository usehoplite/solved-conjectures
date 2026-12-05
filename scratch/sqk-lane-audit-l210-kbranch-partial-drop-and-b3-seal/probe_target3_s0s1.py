r"""
Test exact configuration p(2) < p(S_0) < p(T) < p(S_1) with S_0 not~ S_1 on a real K_2+K_1 digraph.
"""
from fractions import Fraction
from probe_target3_k2k1 import is_source_free, alpha_le_2, get_kings_and_U, is_k2_plus_k1
from probe_target3_mixed import all_qks, phi_val, eval_nu_KP_QA, eval_nu_z2_repaired
from probe_target3_full_closure import eval_nu_S1_T_z2, eval_nu_W_notsim_2

def test_s0_notsim_s1():
    # Vertices:
    # 0,1,2: B (non-edges {0,1}, {0,2}, 1->2)
    # 3: z1 in U(0) & U(1), 3 -> 0,1,2,4,5
    # 4: z2 in U(0) & U(2), 4 -> 0,1,2,3,6 (so 6 in S_0!), 5 -> 4
    # 5: T = W_{->2} (3->5, 5->4, 5->0,1,2, 5->6 or 6->5)
    # 6: S_0 <= A1^(2) (6->3, 2->6, 4->6, 6->0,1, 6 not~ 7..13!)
    # 7..13: S_1 <= A1^(2) = P_7 (all -> 3, 2 -> all, all -> 0,1, all not~ 4, all not~ 6!)
    # Check alpha<=2 on {4, 6, 7}: 4 -> 6! So NOT an IS!
    # Check alpha<=2 on {6, 7, 8}: 7 ~ 8 (P_7 is tournament)! So NOT an IS!
    # Check edges between 5 (T) and 7..13 (S_1): make 5 -> 7..9, 10..13 -> 5 (or all 5->S_1 / S_1->5)
    # Wait: if 5 -> 6, then 5 covers 6. What if 6 -> 5?
    n = 14
    adj = [set() for _ in range(n)]
    adj[1].add(2)
    for v in (0, 1, 2, 4, 5): adj[3].add(v)
    for v in (0, 1, 2, 3, 6): adj[4].add(v)
    adj[5].add(4); adj[5].add(0); adj[5].add(1); adj[5].add(2)
    # 6 in S_0:
    adj[6].add(3); adj[2].add(6); adj[6].add(0); adj[6].add(1); adj[6].add(5)
    # 7..13 in S_1 (P_7):
    for i in range(7):
        u = 7 + i
        adj[u].add(3); adj[2].add(u); adj[u].add(0); adj[u].add(1)
        for d in (1, 2, 4):
            adj[u].add(7 + (i + d) % 7)
        if i < 4: adj[5].add(u)
        else: adj[u].add(5)
    # Check 6 is a king: 6 -> 0,1,3,5; 6->3->2,4; 6->5->7,8,9,10; does 6 reach 11,12,13 in 2 steps?
    # 6->3->2 is 2 steps (not 11,12,13); 6->5->7..10! Make 5 -> 7..13 so 6 reaches all via 6->5->S_1?
    # Wait: if 5 -> all of S_1, then {5} ALONE covers 2, 5, and ALL of S_1!
    # To avoid 5 -> all of S_1, make 6 -> 5 and let 6 reach 11,12,13 via 6->0? No, 0 is sink.
    # Put 6 -> 2? No, then 6 covers 2. Put 6 -> 11, 12, 13 (so 6 is only non-adj to 7,8,9,10)!
    # Actually even better: add 3 -> 11? No, 11 in A_1 so 3 not-> 11.
    # If 6 -> 7..13? Then 6 ~ S_1. We only need 6 to reach 11,12,13 in 2 steps: 6->5->10? No, 11..13 -> 5!
    # Wait: 6 -> 1 -> 2 is 2 steps; to reach 11,12,13 in 2 steps without 6->11,12,13, 6 needs an out-neighbor w with w -> 11,12,13.
    # Since 4->6, if 6->4 (digon 4<->6) doesn't help since 4 not~ 11..13.
    # If 5 -> 11,12,13 AND 7..10 -> 5, then 6->5->11,12,13 AND 6 needs to reach 7..10 in 2 steps -> impossible unless 6->7..10 or 5->7..10!
    # Let's add a dummy king 14 with 6->14 and 14->7..13, 3->14, 14->4, 14->0,1,2,5 (zero weight p[14]=0)!
    n = 15
    adj.append(set())
    adj[6].add(14)
    adj[3].add(14); adj[4].add(14); adj[5].add(14)
    for v in (0, 1, 2, 3, 4, 5, 6): adj[14].add(v)
    for u in range(7, 14):
        adj[14].add(u)
        adj[u].add(14)
    # Wait: 14->u, does 2->14? No, 14->2. Check U(0), U(1), U(2):
    # 0 is sink -> U(0) = {1..14}. 1->2->6..13 -> U(1) = {0,3,4,5,14}. 2->6..13->3,5 -> U(2) = {4} (since 6->14).
    assert is_source_free(n, adj), "not SF"
    assert alpha_le_2(n, adj), "alpha > 2"
    K, B, U = get_kings_and_U(n, adj)
    assert set(B) == {0, 1, 2} and is_k2_plus_k1(B, adj)[0] == 0
    assert 3 in U[0] and 3 in U[1] and 4 in U[0] and 4 in U[2]

    # Now test weights: p(2)=5, p(6)=10 (S_0), p(5)=20 (T), p(7..13)=100/7 each (S_1), m(3)=1/100
    p = [Fraction(0)] * n
    m = [Fraction(0)] * n
    m[3] = Fraction(1, 100)
    p[2] = Fraction(5)
    p[6] = Fraction(10)
    p[5] = Fraction(20)
    for i in range(7): p[7 + i] = Fraction(100, 7)
    p_tot = sum(p); m_tot = sum(m)
    K_P = [5, 6] + list(range(7, 14))
    B_P = [2]
    W_set = {5}
    A1_set = {6} | set(range(7, 14))
    Qstar = (3,)

    phi_Qs = phi_val(Qstar, adj, p, m, p_tot, m_tot)
    phi_nu = eval_nu_KP_QA(K_P, A1_set, adj, p, m, p_tot, m_tot, B_P)
    phi_z2 = eval_nu_z2_repaired(4, K_P, adj, p, m, p_tot, m_tot, set(K), U)
    phi_s1t = eval_nu_S1_T_z2(4, K_P, W_set, adj, p, m, p_tot, m_tot, set(K))
    print(f"S_0 not~ S_1 test (n={n}, p2=5, pS0=10, pT=20, pS1=100, m3=1/100):")
    print(f"  phi(Q*)          = {float(phi_Qs):.4f}")
    print(f"  phi(nu_KP^QA)    = {float(phi_nu):.4f}")
    print(f"  phi(nu_z2)       = {float(phi_z2):.4f}")
    print(f"  phi(nu_S1_T^z2)  = {float(phi_s1t):.4f}")
    print(f"  phi(Thm 3.A)     = {float((phi_Qs+phi_nu)/2):.4f}")
    print(f"  phi(Thm 3.B)     = {float((phi_z2+phi_nu)/2):.4f}")

    # Now try EVEN MORE ADVERSARIAL: make P_7 -> P_23 (no, just make p(5) = 25, p(6) = 15, p(2) = 5, p(S_1) = 100
    # AND make 5 -> all of S_1? Wait: if 5 -> 7..10 (4/7 of S_1), then 7..13->5 is 3/7 of S_1!)
    # What if 5 -> 7..13 (all 7), so 0/7 of S_1 -> 5?!
    for i in range(7):
        u = 7 + i
        adj[u].discard(5)
        adj[5].add(u)
    phi_Qs = phi_val(Qstar, adj, p, m, p_tot, m_tot)
    phi_nu = eval_nu_KP_QA(K_P, A1_set, adj, p, m, p_tot, m_tot, B_P)
    phi_z2 = eval_nu_z2_repaired(4, K_P, adj, p, m, p_tot, m_tot, set(K), U)
    phi_s1t = eval_nu_S1_T_z2(4, K_P, W_set, adj, p, m, p_tot, m_tot, set(K))
    print(f"\nWith 5 -> all of S_1 (so nu_z2 gets 0 on T!):")
    print(f"  phi(nu_KP^QA)    = {float(phi_nu):.4f}")
    print(f"  phi(nu_z2)       = {float(phi_z2):.4f}")
    print(f"  phi(nu_S1_T^z2)  = {float(phi_s1t):.4f}")
    print(f"  phi(Thm 3.B)     = {float((phi_z2+phi_nu)/2):.4f}")
    print(f"  phi({{5}})       = {float(phi_val((5,), adj, p, m, p_tot, m_tot)):.4f}")

if __name__ == "__main__":
    test_s0_notsim_s1()
