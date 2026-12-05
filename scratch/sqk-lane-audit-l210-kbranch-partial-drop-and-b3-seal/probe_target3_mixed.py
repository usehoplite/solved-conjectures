r"""
Exact Fraction Farkas audit of Theorem 3.B and targeted search for the mixed (W, A_1^(2)) corner case
of |V \ K(D)| <= 3 (alpha(D) <= 2).
"""
import random
from fractions import Fraction
from probe_target3_k2k1 import is_source_free, alpha_le_2, get_kings_and_U, is_k2_plus_k1, random_k2k1_digraph

def all_qks(n, adj):
    qks = []
    def reach2_set(Q):
        r = set(Q)
        for u in Q:
            r |= adj[u]
            for v in adj[u]:
                r |= adj[v]
        return r
    for i in range(n):
        if len(reach2_set({i})) == n:
            qks.append((i,))
    for i in range(n):
        for j in range(i+1, n):
            if j in adj[i] or i in adj[j]:
                continue
            if len(reach2_set({i, j})) == n:
                qks.append((i, j))
    return qks

def phi_val(Q, adj, p, m, p_tot, m_tot):
    cov = set(Q)
    for u in Q:
        cov |= adj[u]
    p_cov = sum(p[v] for v in cov)
    m_in = sum(m[v] for v in Q)
    return (p_cov - p_tot / 2) + (m_tot / 2 - m_in)

def build_Q_star_z1(n, adj, Kset, B_P, z1):
    if z1 not in Kset:
        return None
    def covers_BP(Q):
        cov = set(Q)
        for u in Q: cov |= adj[u]
        return all(b in cov for b in B_P)
    if covers_BP((z1,)):
        return (z1,)
    for b in (0, 1, 2):
        if b != z1 and b not in adj[z1] and z1 not in adj[b]:
            if covers_BP((z1, b)):
                return (z1, b)
    return None

def build_Q_A(x, adj, B_P):
    cov = {x} | adj[x]
    if all(b in cov for b in B_P):
        return (x,)
    best = (x,)
    best_cnt = sum(1 for b in B_P if b in cov)
    for b in B_P:
        if b not in adj[x] and x not in adj[b]:
            c2 = cov | {b} | adj[b]
            cnt = sum(1 for u in B_P if u in c2)
            if cnt > best_cnt:
                best_cnt = cnt
                best = (x, b)
    return best

def eval_nu_KP_QA(K_P, A1_set, adj, p, m, p_tot, m_tot, B_P):
    pKP = sum(p[x] for x in K_P)
    if pKP == 0:
        return Fraction(0)
    exp_phi = Fraction(0)
    for x in K_P:
        qx = p[x] / pKP
        Ix = [y for y in K_P if y != x and y not in adj[x] and x not in adj[y]]
        pIx = sum(p[y] for y in Ix)
        if pIx == 0:
            Q = build_Q_A(x, adj, B_P) if x in A1_set else (x,)
            exp_phi += qx * phi_val(Q, adj, p, m, p_tot, m_tot)
        else:
            for y in Ix:
                exp_phi += qx * (p[y] / pIx) * phi_val((x, y), adj, p, m, p_tot, m_tot)
    return exp_phi

def eval_nu_z2_repaired(z2, K_P, adj, p, m, p_tot, m_tot, Kset, U):
    KP2 = [x for x in K_P if x in adj[2]]
    if z2 is None:
        return phi_val((0, 2), adj, p, m, p_tot, m_tot)
    if z2 == 1:
        cand = [x for x in KP2 if 1 not in adj[x] and x not in adj[1]]
        pc = sum(p[x] for x in cand)
        if pc == 0:
            return None
        return sum((p[x] / pc) * phi_val((x, 1), adj, p, m, p_tot, m_tot) for x in cand)
    if z2 in Kset:
        if 2 not in adj[z2] and z2 not in adj[2]:
            return phi_val((z2, 2), adj, p, m, p_tot, m_tot)
        if 2 in adj[z2]:
            Iz = [x for x in KP2 if x != z2 and x not in adj[z2] and z2 not in adj[x]]
            pIz = sum(p[x] for x in Iz)
            if pIz == 0:
                return phi_val((z2,), adj, p, m, p_tot, m_tot)
            return sum((p[x] / pIz) * phi_val((z2, x), adj, p, m, p_tot, m_tot) for x in Iz)
    return None

def test_mixed_corner():
    rng = random.Random(2026)
    tested = 0
    thm3A_esc = 0
    thm3B_raw_esc = 0
    thm3B_rep_esc = 0
    full_qk_esc = 0
    mixed_cross_nonedge = 0
    for _ in range(1500):
        res = random_k2k1_digraph(rng.randint(7, 10), rng, digon_prob=0.15)
        if res is None: continue
        n, adj, K, B, U, z1 = res
        Kset = set(K)
        A1_2 = [x for x in K if x != z1 and z1 in adj[x] and x not in adj[z1] and x in adj[2]]
        W = [x for x in K if x != z1 and x in adj[z1]]
        if not A1_2 or not W:
            continue
        has_cross = any((w not in adj[a] and a not in adj[w]) for a in A1_2 for w in W)
        if has_cross:
            mixed_cross_nonedge += 1

        for trial in range(4):
            p = [Fraction(0)] * n
            m = [Fraction(0)] * n
            m[z1] = Fraction(1)
            for b in (0, 1, 2):
                p[b] = Fraction(rng.choice([0, 2, 5, 10]))
            if p[2] == 0: p[2] = Fraction(5)
            for a in A1_2:
                p[a] = Fraction(rng.randint(3, 10))
            for w in W:
                p[w] = Fraction(rng.randint(1, 5))
            if trial == 3:
                for x in K:
                    if x != z1 and x not in A1_2 and x not in W:
                        p[x] = Fraction(rng.randint(0, 3))
            p_tot = sum(p)
            m_tot = sum(m)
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

            if phi_Qs + phi_nu >= 0:
                continue
            thm3A_esc += 1

            u02 = U[0] & U[2]
            best_rep = max(phi_nu, (phi_Qs + phi_nu) / 2)
            best_raw = best_rep
            if not u02:
                val = eval_nu_z2_repaired(None, K_P, adj, p, m, p_tot, m_tot, Kset, U)
                if val is not None:
                    best_rep = max(best_rep, (val + phi_nu) / 2)
            else:
                for z2 in u02:
                    if z2 == z1: continue
                    val = eval_nu_z2_repaired(z2, K_P, adj, p, m, p_tot, m_tot, Kset, U)
                    if val is not None:
                        best_rep = max(best_rep, (val + phi_nu) / 2)
                        if z2 == 1 or (z2 in Kset and 2 in adj[z2]):
                            best_raw = max(best_raw, (val + phi_nu) / 2)

            if best_raw < 0:
                thm3B_raw_esc += 1
            if best_rep < 0:
                thm3B_rep_esc += 1
                qks = all_qks(n, adj)
                best_any = max(phi_val(Q, adj, p, m, p_tot, m_tot) for Q in qks)
                if best_any < 0:
                    full_qk_esc += 1
                if thm3B_rep_esc <= 3:
                    print(f"  [THM 3.B ESCAPER!] n={n}, has_cross={has_cross}, best_rep={best_rep}, best_any={best_any}")
                    print(f"    phi_Qs={phi_Qs}, phi_nu={phi_nu}, U0={U[0]}, U1={U[1]}, U2={U[2]}, A1_2={A1_2}, W={W}")
                    print(f"    p={[int(x) for x in p]}, z1={z1}")
                    winners = [Q for Q in qks if phi_val(Q, adj, p, m, p_tot, m_tot) >= 0]
                    print(f"    Winning QKs ({len(winners)}): {winners[:8]}")

    print(f"Tested {tested} gamma>1/2 mixed-(W,A1_2) instances (cross-non-edge digraphs: {mixed_cross_nonedge}):")
    print(f"  Thm 3.A escapers:        {thm3A_esc}")
    print(f"  Thm 3.B (raw) escapers:  {thm3B_raw_esc}")
    print(f"  Thm 3.B (rep) escapers:  {thm3B_rep_esc}")
    print(f"  Full JSS escapers:       {full_qk_esc}")

if __name__ == "__main__":
    test_mixed_corner()
