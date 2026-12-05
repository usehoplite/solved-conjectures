r"""
Comprehensive exact-Fraction stress test for 100% Zero-Induction Closure of K_2 + K_1 (|V \ K(D)| <= 3, alpha(D) <= 2),
testing our Repaired z_2-Duality + new distributions nu_{S_1 U T}^{z_2} and nu_{W_{not~2}, 2} across all regimes.
"""
import random
from fractions import Fraction
from probe_target3_k2k1 import is_source_free, alpha_le_2, get_kings_and_U, is_k2_plus_k1, random_k2k1_digraph
from probe_target3_mixed import all_qks, phi_val, build_Q_star_z1, eval_nu_KP_QA, eval_nu_z2_repaired

def eval_nu_S1_T_z2(z2, K_P, W_set, adj, p, m, p_tot, m_tot, Kset):
    """
    New distribution nu_{S1 U T}^{z2}:
    Let S = K_P cap N^+(2), S1 = {x in S : x not~ z2}, T = {y in W_set : y -> 2 and 2 not-> y}.
    On U = S1 U T: draw u ~ p(u)/p(U).
      If I_U(u) != empty: draw v ~ p(v)/p(I_U(u)) and output {u, v}.
      Else if u in T: output {u}.
      Else (u in S1): output {z2, u}.
    Every Q covers 2 with prob 1, covers >= 1/2 of S1 U T, and has m(Q) <= m(z2) < m(V)/2!
    """
    if z2 not in Kset or 2 not in adj[z2]:
        return None
    S = [x for x in K_P if x in adj[2]]
    S1 = [x for x in S if x != z2 and x not in adj[z2] and z2 not in adj[x]]
    T = [y for y in K_P if y in W_set and 2 in adj[y] and y not in adj[2]]
    U = S1 + T
    pU = sum(p[u] for u in U)
    if pU == 0:
        return None
    Tset = set(T)
    exp_phi = Fraction(0)
    for u in U:
        qu = p[u] / pU
        Iu = [v for v in U if v != u and v not in adj[u] and u not in adj[v]]
        pIu = sum(p[v] for v in Iu)
        if pIu > 0:
            for v in Iu:
                exp_phi += qu * (p[v] / pIu) * phi_val((u, v), adj, p, m, p_tot, m_tot)
        else:
            Q = (u,) if u in Tset else (z2, u)
            exp_phi += qu * phi_val(Q, adj, p, m, p_tot, m_tot)
    return exp_phi

def eval_nu_W_notsim_2(K_P, W_set, adj, p, m, p_tot, m_tot):
    """
    New distribution nu_{W_{not~2}, 2}:
    Let W0 = {y in W_set : y not~ 2}. Semicomplete by alpha<=2.
    Draw y in W0 ~ p(y)/p(W0) and output {y, 2}.
    Covers 2 (100%), K_P^(2) (100%), and >= 1/2 of W0!
    """
    W0 = [y for y in K_P if y in W_set and 2 not in adj[y] and y not in adj[2]]
    pW0 = sum(p[y] for y in W0)
    if pW0 == 0:
        return None
    return sum((p[y] / pW0) * phi_val((y, 2), adj, p, m, p_tot, m_tot) for y in W0)

def stress_test():
    rng = random.Random(777)
    tested = 0
    thm3A_esc = 0
    thm3B_rep_esc = 0
    new_family_esc = 0
    # Also test adversarial weight profiles: extreme p(2), p(0), p(1), tiny m(z1), huge m(z1), m(z2)=0.49
    for _ in range(1200):
        res = random_k2k1_digraph(rng.randint(7, 10), rng, digon_prob=0.15)
        if res is None: continue
        n, adj, K, B, U, z1 = res
        Kset = set(K)
        A1_2 = [x for x in K if x != z1 and z1 in adj[x] and x not in adj[z1] and x in adj[2]]
        W = [x for x in K if x != z1 and x in adj[z1]]
        if not A1_2 or not W:
            continue
        W_set = set(W)
        for mode in range(5):
            p = [Fraction(0)] * n
            m = [Fraction(0)] * n
            if mode == 0:
                # Pure mixed (W, A1_2) + p(2), tiny m(z1)
                m[z1] = Fraction(1, 10)
                p[2] = Fraction(rng.choice([2, 5, 10, 25, 50]))
                for a in A1_2: p[a] = Fraction(rng.randint(5, 15))
                for w in W: p[w] = Fraction(rng.randint(1, 10))
            elif mode == 1:
                # Mixed (W, A1_2) + all B_P={0,1,2}, m(z1)=1
                m[z1] = Fraction(1)
                for b in (0, 1, 2): p[b] = Fraction(rng.randint(1, 15))
                for a in A1_2: p[a] = Fraction(rng.randint(5, 15))
                for w in W: p[w] = Fraction(rng.randint(1, 8))
            elif mode == 2:
                # Large m(z1), secondary m(z2) close to 1/2
                m[z1] = Fraction(51)
                u02 = [z for z in (U[0] & U[2]) if z != z1]
                if u02: m[u02[0]] = Fraction(49)
                for b in (0, 1, 2): p[b] = Fraction(rng.randint(0, 20))
                if p[2] == 0: p[2] = Fraction(10)
                for a in A1_2: p[a] = Fraction(rng.randint(4, 12))
                for w in W: p[w] = Fraction(rng.randint(1, 8))
            elif mode == 3:
                # Include N1 and A1_0 as well
                m[z1] = Fraction(rng.choice([1, 20, 100]))
                for b in (0, 1, 2): p[b] = Fraction(rng.randint(0, 15))
                for x in K:
                    if x != z1 and m[x] == 0:
                        p[x] = Fraction(rng.randint(0, 10))
            else:
                # Adversarial: zero p(0), p(1), p(2) < p(W) < p(A1_2), m(z1)=1/100
                m[z1] = Fraction(1, 100)
                p[2] = Fraction(rng.randint(1, 8))
                for w in W: p[w] = Fraction(rng.randint(5, 15))
                for a in A1_2: p[a] = Fraction(rng.randint(10, 30))
            # Enforce P cap M = empty
            for v in range(n):
                if p[v] > 0 and m[v] > 0:
                    d = min(p[v], m[v])
                    p[v] -= d; m[v] -= d
            p_tot = sum(p); m_tot = sum(m)
            if p_tot == 0: continue
            B_P = [b for b in (0, 1, 2) if p[b] > 0]
            K_P = [x for x in K if p[x] > 0]
            Qstar = build_Q_star_z1(n, adj, Kset, B_P, z1)
            if Qstar is None: continue
            cov_Qs = set(Qstar)
            for u in Qstar: cov_Qs |= adj[u]
            p_unc = sum(p[x] for x in K_P if x not in cov_Qs)
            p_KP = sum(p[x] for x in K_P)
            if p_KP == 0 or 2 * p_unc <= p_KP:
                continue

            tested += 1
            A1_set = {x for x in K_P if z1 in adj[x] and x not in adj[z1]}
            phi_Qs = phi_val(Qstar, adj, p, m, p_tot, m_tot)
            phi_nu = eval_nu_KP_QA(K_P, A1_set, adj, p, m, p_tot, m_tot, B_P)
            if (phi_Qs + phi_nu) / 2 >= 0:
                continue
            thm3A_esc += 1

            u02 = U[0] & U[2]
            cands_3B = [phi_nu, (phi_Qs + phi_nu) / 2]
            cands_new = list(cands_3B)
            v_w0 = eval_nu_W_notsim_2(K_P, W_set, adj, p, m, p_tot, m_tot)
            if v_w0 is not None:
                cands_new.append(v_w0)
                cands_new.append((v_w0 + phi_nu) / 2)
            if not u02:
                val = eval_nu_z2_repaired(None, K_P, adj, p, m, p_tot, m_tot, Kset, U)
                if val is not None:
                    cands_3B.append((val + phi_nu) / 2)
                    cands_new.append(val)
                    cands_new.append((val + phi_nu) / 2)
            else:
                for z2 in u02:
                    if z2 == z1: continue
                    val = eval_nu_z2_repaired(z2, K_P, adj, p, m, p_tot, m_tot, Kset, U)
                    if val is not None:
                        cands_3B.append((val + phi_nu) / 2)
                        cands_new.append(val)
                        cands_new.append((val + phi_nu) / 2)
                    v_s1t = eval_nu_S1_T_z2(z2, K_P, W_set, adj, p, m, p_tot, m_tot, Kset)
                    if v_s1t is not None:
                        cands_new.append(v_s1t)
                        cands_new.append((v_s1t + phi_nu) / 2)

            if max(cands_3B) < 0:
                thm3B_rep_esc += 1
            if max(cands_new) < 0:
                new_family_esc += 1
                print(f"  [NEW FAMILY ESCAPER!] mode={mode}, n={n}, max_new={max(cands_new)}")

    print(f"Tested {tested} gamma>1/2 instances across 5 adversarial weight modes:")
    print(f"  Thm 3.A escapers:           {thm3A_esc}")
    print(f"  Thm 3.B (rep) escapers:     {thm3B_rep_esc}")
    print(f"  NEW Family escapers:        {new_family_esc}")

if __name__ == "__main__":
    stress_test()
