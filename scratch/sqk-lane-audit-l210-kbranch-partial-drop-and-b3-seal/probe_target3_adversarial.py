r"""
Targeted adversarial construction for the mixed (W, A_1^(2)) corner case of K_2 + K_1.
Checks:
1. Can W = W_{->2} break max(nu_{KP}^{QA}, Thm 3.A, Thm 3.B)?
2. Can W = W_{not~2} break max(nu_{KP}^{QA}, Thm 3.A, Thm 3.B)?
3. Does adding nu_{W_{not~2}, 2} (and/or 3-way convex combination) seal 100%?
"""
from fractions import Fraction
from probe_target3_k2k1 import is_source_free, alpha_le_2, get_kings_and_U, is_k2_plus_k1
from probe_target3_mixed import all_qks, phi_val, build_Q_star_z1, eval_nu_KP_QA, eval_nu_z2_repaired

def build_adversarial_W_not_sim_2():
    # Build a real source-free alpha<=2 K2+K1 digraph with:
    # B = {0, 1, 2}, non-edges {0,1}, {0,2}, 1 -> 2.
    # z1 = 3 in U(0) & U(1), z1 -> 0, 1, 2.
    # z2 = 4 in U(0) & U(2), z2 -> 0, 1, 2, z2 -> z1 (or z1 -> z2).
    # W = {5} (z1 -> 5, 5 not~ 2, 5 -> z2, 5 -> 0, 5 -> 1).
    # A1^(2) = {6, 7, 8} (C_3: 6->7->8->6; all -> z1; 2 -> all; all -> 0, 1; all not~ z2; 5 not~ 6, 5->7, 8->5).
    # Wait: check alpha<=2!
    # Non-edges: {0,1}, {0,2}, {5,2}, {5,6}, {4,6}, {4,7}, {4,8}.
    # Wait: {5, 2, 6} has 2->6 so NOT IS! {4, 6, 7} has 6->7 so NOT IS!
    # Check {4, 5, 6}: 5->4 so NOT IS!
    # Check U(0), U(1), U(2):
    # We need 3 in U(0) & U(1), 4 in U(0) & U(2), and 3,4,5,6,7,8 all kings!
    n = 9
    adj = [set() for _ in range(n)]
    # 1 -> 2
    adj[1].add(2)
    # z1 = 3: 3 -> 0, 1, 2, 5; 6,7,8 -> 3; 4 -> 3
    for v in (0, 1, 2, 5): adj[3].add(v)
    for v in (4, 6, 7, 8): adj[v].add(3)
    # z2 = 4: 4 -> 0, 1, 2, 3; 5 -> 4; 4 not~ 6,7,8? Wait: if 4 not~ 6,7,8 then 4 reaches 6,7,8 via 4->2->6,7,8!
    for v in (0, 1, 2, 3): adj[4].add(v)
    adj[5].add(4)
    # 5 in W: 3 -> 5, 5 -> 4, 5 -> 0, 5 -> 1, 5 not~ 2, 5 not~ 6, 5 -> 7, 8 -> 5
    adj[5].add(0); adj[5].add(1); adj[5].add(7); adj[8].add(5)
    # A1^(2) = {6,7,8}: 2 -> 6,7,8; 6->7->8->6; 6,7,8 -> 0, 1
    for v in (6, 7, 8):
        adj[2].add(v)
        adj[v].add(0); adj[v].add(1)
    adj[6].add(7); adj[7].add(8); adj[8].add(6)
    # Check 0's out-neighbors: 0 cannot -> 3,4,5,6,7,8? Wait: 0 needs at least 1 out-neighbor? No, sinks allowed, or 0->5 (wait 5->4 would put 4 in reach2(0)!).
    # So 0 is a sink! Let's check source-free: 0 has in-neighbors 3,4,5,6,7,8.
    # Check 1's out-neighbors: 1 -> 2 (so 1 reaches 6,7,8 in 2 steps, misses 0,3,4,5).
    # Check 2's out-neighbors: 2 -> 6,7,8 (so 2 reaches 0,1,3,5 in 2 steps, misses 4!).
    # Check kings:
    # 3 -> 0,1,2,5 -> 4,6,7,8 (king!)
    # 4 -> 0,1,2,3 -> 5,6,7,8 (king!)
    # 5 -> 0,1,4,7 -> 2,3,8; 5->7->8, 5->4->2->6? No, 5->4->2 is 2 steps, 5->7->8 is 2 steps, does 5 reach 6 in 2 steps?
    # 5->7->8 not 6! Add 4->6? No, we want 4 not~ 6. Make 5 -> 8, 7 -> 5? Wait: 6->7->8->6, so 5->8 doesn't reach 7 in 2 steps, wait: 5->8->6 (reaches 6!), 5->4->2 (reaches 2), 5->7? If 5->7 AND 5->8, then 5 reaches 6 via 8->6!
    adj[5].add(8); adj[8].discard(5)
    # Wait: if 5->7 and 5->8, does 6 reach 5 in 2 steps? 6->3->5 (yes!). Does 7 reach 5? 7->3->5! Does 8 reach 5? 8->3->5!
    # Check 6,7,8 reach 4 in 2 steps: 6->3->5 (no 4), 6->1->2 (no 4), 6->0 (no 4)! Add 3->4 (digon 3<->4)!
    adj[3].add(4)
    # Wait: if 3->4, then 2->6->3 is 2 steps, still 2 doesn't reach 4 in 2 steps! And 6->3->4 reaches 4 in 2 steps!
    assert is_source_free(n, adj), "not SF"
    assert alpha_le_2(n, adj), "alpha > 2"
    K, B, U = get_kings_and_U(n, adj)
    print(f"Adversarial W_not~2 digraph: n={n}, K={K}, B={B}, U={U}")
    assert set(B) == {0, 1, 2} and is_k2_plus_k1(B, adj)[0] == 0

    # Test weights: p(2) = P2, p(5) = w, p(6)=p(7)=p(8)=a/3, m(3)=1
    # Try P2 = 100, w = 20, p(6)=p(7)=p(8)=15 (a = 45 > w = 20)
    p = [Fraction(0)] * n
    m = [Fraction(0)] * n
    m[3] = Fraction(1)
    p[2] = Fraction(100)
    p[5] = Fraction(20)
    p[6] = Fraction(15); p[7] = Fraction(15); p[8] = Fraction(15)
    p_tot = sum(p); m_tot = sum(m)
    K_P = [5, 6, 7, 8]
    B_P = [2]
    A1_set = {6, 7, 8}
    Qstar = (3,)
    phi_Qs = phi_val(Qstar, adj, p, m, p_tot, m_tot)
    phi_nu = eval_nu_KP_QA(K_P, A1_set, adj, p, m, p_tot, m_tot, B_P)
    phi_z2 = eval_nu_z2_repaired(4, K_P, adj, p, m, p_tot, m_tot, set(K), U)
    phi_52 = phi_val((5, 2), adj, p, m, p_tot, m_tot)
    print(f"  p(2)=100, p(W)=20, p(A1_2)=45 (gamma=45/65=9/13 > 1/2):")
    print(f"    phi(nu_KP^QA)               = {phi_nu} ({float(phi_nu):.4f})")
    print(f"    phi(Thm 3.A: Qs+nu)/2       = {(phi_Qs+phi_nu)/2} ({float((phi_Qs+phi_nu)/2):.4f})")
    print(f"    phi(Thm 3.B: z2+nu)/2       = {(phi_z2+phi_nu)/2} ({float((phi_z2+phi_nu)/2):.4f})")
    print(f"    phi({{5, 2}}) [NEW REPAIR!]  = {phi_52} ({float(phi_52):.4f})")

def build_adversarial_W_to_2():
    # Same digraph, except 5 -> 2 instead of 5 not~ 2!
    # Wait: if 5 -> 2, then when 5 is drawn in nu_KP^QA, 5 covers 2 (prob w/(a+w))!
    # Can Thm 3.A AND Thm 3.B STILL both fail when 5 -> 2?!
    # Let's check! In Thm 3.A:
    #   (phi_Qs + phi_nu)/2 = (1/2) * (c_2 * P2 + w/2 - a/2 + SoS_surplus)
    # If P2 is LARGE, c_2 * P2 >= (w/(a+w)) * P2 makes Thm 3.A HUGE POSITIVE!!
    # If P2 is SMALL (say P2 = 0), then nu_KP^QA ALONE is >= 0!!
    # WAIT A SECOND! Check intermediate P2!
    # We need:
    #   nu_KP^QA < 0  =>  c_2 * P2 < (1/2) P2  =>  c_2 < 1/2  (holds since w/(a+w) < 1/2)
    #   Thm 3.A < 0   =>  c_2 * P2 < (a - w)/2
    #   Thm 3.B < 0   =>  (z2 covers 2 and >= a/2 of A1_2, misses w) => c_2 * P2 + (1/2)*(a/2 - w/2)? No!
    #   Wait: compute Thm 3.B = (phi_z2 + phi_nu)/2 explicitly!
    #     phi_z2 >= P2/2 + a/2 - (P2 + a + w)/2 + m/2 - m(z2) = -w/2 + m/2 - m(z2)
    #     Wait: if m(z2) = 0 (since m(z1) = 1 and z2 != z1!!), THEN phi_z2 has +m(V)/2 = +1/2!!
    #     Even if m(V) = 0, phi_z2 >= -w/2, and phi_nu >= c_2 * P2 - P2/2 + SoS_surplus!
    #     So Thm 3.B = (phi_z2 + phi_nu)/2 >= (1/2)*(-w/2 + c_2*P2 - P2/2) = -(w + (1 - 2*c_2)*P2)/4 < 0!!
    # WHOA!! CHECK THAT!!
    n = 9
    adj = [set() for _ in range(n)]
    adj[1].add(2)
    for v in (0, 1, 2, 4, 5): adj[3].add(v)
    for v in (4, 6, 7, 8): adj[v].add(3)
    for v in (0, 1, 2, 3): adj[4].add(v)
    adj[5].add(4)
    adj[5].add(0); adj[5].add(1); adj[5].add(2); adj[5].add(7); adj[5].add(8)
    for v in (6, 7, 8):
        adj[2].add(v)
        adj[v].add(0); adj[v].add(1)
    adj[6].add(7); adj[7].add(8); adj[8].add(6)
    assert is_source_free(n, adj) and alpha_le_2(n, adj)
    K, B, U = get_kings_and_U(n, adj)
    # Set m(3) = 1, scale p so m(V)=1 is tiny compared to p (or m(V) = 0? No, if m=0 then Qstar alone wins!
    # We need m(3) >= 2 * phi_p(Qstar) so Qstar alone fails: phi(Qstar) = (P2 + w - a)/2 - m(3)/2 < 0!)
    # Try P2 = 10, w = 20, p(6)=p(7)=p(8)=20 (a = 60), m(3) = 200? No, if m(3)=200 then nu_KP^QA has +m/2 = +100 > P2/2 = 5!
    # WAIT A SECOND!!
    # For Qstar ALONE to fail:  (P2 + w - a)/2 - m(3)/2 < 0  =>  m(3) > P2 + w - a.
    # For nu_KP^QA ALONE to fail: c_2*P2 - P2/2 + m(3)/2 < 0 =>  m(3) < (1 - 2*c_2)*P2!
    # Let's pick P2 = 40, w = 10, a = 60 (p(6)=p(7)=p(8)=20), m(3) = 10!
    # Check: P2 + w - a = 40 + 10 - 60 = -10 < 10 (so Qstar fails even at m=0? Wait: if m=0, nu_z2 alone?
    # Wait: nu_z2 has m(z2) = 0!! So phi(nu_z2) = -w/2 + m(3)/2 = -5 + 5 = 0!
    # WHAT IF m(3) = 1 (tiny) and P2 = 40, w = 10, a = 60?!
    p = [Fraction(0)] * n
    m = [Fraction(0)] * n
    m[3] = Fraction(1)
    p[2] = Fraction(40)
    p[5] = Fraction(10)
    p[6] = Fraction(20); p[7] = Fraction(20); p[8] = Fraction(20)
    p_tot = sum(p); m_tot = sum(m)
    K_P = [5, 6, 7, 8]
    B_P = [2]
    A1_set = {6, 7, 8}
    Qstar = (3,)
    phi_Qs = phi_val(Qstar, adj, p, m, p_tot, m_tot)
    phi_nu = eval_nu_KP_QA(K_P, A1_set, adj, p, m, p_tot, m_tot, B_P)
    phi_z2 = eval_nu_z2_repaired(4, K_P, adj, p, m, p_tot, m_tot, set(K), U)
    print(f"\nAdversarial W_->2 digraph: n={n}, p(2)=40, p(W)=10, p(A1_2)=60, m(3)=1:")
    print(f"    phi(Q*)                     = {phi_Qs} ({float(phi_Qs):.4f})")
    print(f"    phi(nu_KP^QA)               = {phi_nu} ({float(phi_nu):.4f})")
    print(f"    phi(nu_z2)                  = {phi_z2} ({float(phi_z2):.4f})")
    print(f"    phi(Thm 3.A: Qs+nu)/2       = {(phi_Qs+phi_nu)/2} ({float((phi_Qs+phi_nu)/2):.4f})")
    print(f"    phi(Thm 3.B: z2+nu)/2       = {(phi_z2+phi_nu)/2} ({float((phi_z2+phi_nu)/2):.4f})")
    qks = all_qks(n, adj)
    winners = [(Q, phi_val(Q, adj, p, m, p_tot, m_tot)) for Q in qks if phi_val(Q, adj, p, m, p_tot, m_tot) >= 0]
    print(f"    Winning single QKs ({len(winners)}): {[(Q, float(v)) for Q, v in winners[:5]]}")

if __name__ == "__main__":
    build_adversarial_W_not_sim_2()
    build_adversarial_W_to_2()
