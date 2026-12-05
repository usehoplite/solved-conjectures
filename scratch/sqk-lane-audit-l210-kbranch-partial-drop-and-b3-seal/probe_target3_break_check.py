r"""
Exact test of P_2 = 5, w = 10, a = 100 on real K_2+K_1 digraph with A_1^(2) = T_7 (Paley tournament on 7 vertices)
and W = W_{->2} = {5}, to see if nu_KP^QA, Thm 3.A, Thm 3.B all fail simultaneously and what QK wins!
"""
from fractions import Fraction
from probe_target3_k2k1 import is_source_free, alpha_le_2, get_kings_and_U, is_k2_plus_k1
from probe_target3_mixed import all_qks, phi_val, eval_nu_KP_QA, eval_nu_z2_repaired

def test_t7_mixed(w_to_a_mode="all_from_a"):
    # Vertices: 0,1,2 (B), 3 (z1), 4 (z2), 5 (W_{->2}), 6..12 (A1^(2) = P_7)
    n = 13
    adj = [set() for _ in range(n)]
    adj[1].add(2)
    for v in (0, 1, 2, 4, 5): adj[3].add(v)
    adj[4].add(3)
    for v in (0, 1, 2): adj[4].add(v)
    adj[5].add(4); adj[5].add(0); adj[5].add(1); adj[5].add(2)
    # P_7 on 6..12: QR mod 7 = {1, 2, 4}
    for i in range(7):
        u = 6 + i
        adj[u].add(3) # u -> z1
        adj[2].add(u) # 2 -> u
        adj[u].add(0); adj[u].add(1)
        for d in (1, 2, 4):
            adj[u].add(6 + (i + d) % 7)
        # Edges between 5 (W) and u in A1^(2):
        if w_to_a_mode == "all_from_a":
            adj[u].add(5) # u -> 5 (so A1^(2) covers W!)
        elif w_to_a_mode == "all_to_a":
            adj[5].add(u) # 5 -> u (so W covers A1^(2)!)
        elif w_to_a_mode == "half_half":
            if i < 3: adj[5].add(u)
            elif i < 6: adj[u].add(5)
            # i == 6: non-edge 5 not~ 12!
    assert is_source_free(n, adj), "not SF"
    assert alpha_le_2(n, adj), "alpha > 2"
    K, B, U = get_kings_and_U(n, adj)
    assert set(B) == {0, 1, 2} and is_k2_plus_k1(B, adj)[0] == 0
    assert 3 in U[0] and 3 in U[1] and 4 in U[0] and 4 in U[2]

    p = [Fraction(0)] * n
    m = [Fraction(0)] * n
    m[3] = Fraction(1, 10) # tiny m(z1)
    p[2] = Fraction(5)
    p[5] = Fraction(10)
    for i in range(7):
        p[6 + i] = Fraction(100, 7)
    p_tot = sum(p); m_tot = sum(m)
    K_P = [5] + list(range(6, 13))
    B_P = [2]
    A1_set = set(range(6, 13))
    Qstar = (3,)
    phi_Qs = phi_val(Qstar, adj, p, m, p_tot, m_tot)
    phi_nu = eval_nu_KP_QA(K_P, A1_set, adj, p, m, p_tot, m_tot, B_P)
    phi_z2 = eval_nu_z2_repaired(4, K_P, adj, p, m, p_tot, m_tot, set(K), U)
    print(f"Mode={w_to_a_mode}:")
    print(f"  phi(Q*)             = {float(phi_Qs):.4f}")
    print(f"  phi(nu_KP^QA)       = {float(phi_nu):.4f}")
    print(f"  phi(nu_z2)          = {float(phi_z2):.4f}")
    print(f"  phi(Thm 3.A)        = {float((phi_Qs+phi_nu)/2):.4f}")
    print(f"  phi(Thm 3.B)        = {float((phi_z2+phi_nu)/2):.4f}")
    qks = all_qks(n, adj)
    best = sorted([(phi_val(Q, adj, p, m, p_tot, m_tot), Q) for Q in qks], reverse=True)
    print(f"  Top 5 QKs: {[(Q, round(float(v), 4)) for v, Q in best[:5]]}")

if __name__ == "__main__":
    for mode in ("all_from_a", "all_to_a", "half_half"):
        test_t7_mixed(mode)
