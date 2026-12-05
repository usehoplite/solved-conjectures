from fractions import Fraction
import itertools
from explore import all_qks, exact_wlqk_lp
from probe_all import exact_lp_with_constraint

def fast_wlqk_ge_half(n, qks, c_uM=None):
    """
    Fast exact check whether t >= 1/2 (returns True if t >= 1/2, False otherwise).
    First check a quick heuristic (uniform over QKs, or greedily 2 QKs covering V) before running exact Simplex!
    """
    full = (1 << n) - 1
    # Deduplicate cov1
    covs = list(set(c for _, c in qks))
    if not covs:
        return False
    # 1. Check if any single QK covers all V
    if full in covs:
        return True
    # 2. Check if any pair of QKs covers all V (Strong-P => t >= 1/2!)
    m = len(covs)
    for i in range(m):
        ci = covs[i]
        for j in range(i + 1, m):
            if (ci | covs[j]) == full:
                return True
    # 3. Check if uniform over all covs covers every vertex >= m/2 times
    ok_unif = True
    for v in range(n):
        if 2 * sum((c >> v) & 1 for c in covs) < m:
            ok_unif = False
            break
    if ok_unif:
        return True
    # 4. Run exact Simplex!
    t, _, _ = exact_wlqk_lp(n, qks)
    if t >= Fraction(1, 2):
        return True
    if c_uM is not None:
        t2, _, _ = exact_lp_with_constraint(n, qks, [(c_uM, Fraction(1, 2))])
        return t2 >= Fraction(1, 2)
    return False

def audit_42():
    """
    Exhaustive audit of H_tilde(4, 2) under delta^-(M^-) >= 2 across ALL 4 non-isomorphic 4-tournaments!
    Vertices: 0=u*, 1=a*, 2,3,4,5=B (4-tournament), 6,7=M^- (2 vertices: either 6->7 or non-edge {6,7}).
    Wait: in M^- of size 2:
      - Case M1: 6 -> 7 (arc)
      - Case M0: {6, 7} non-edge! (Then by alpha(D) <= 2, every b in B is adjacent to 6 or 7!)
    Between B (4) and M^- (2): 3^8 = 6,561 attachments.
    From a* to M^-: 2^2 = 4 subsets (00, 01, 10, 11).
    Require delta^-(m_j) >= 2 in D: in_M(m_j) + in_B(m_j) + in_a(m_j) >= 2 for j in {0, 1}.
    """
    # The 4 non-isomorphic 4-tournaments:
    t4_list = [
        ("T4",       [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
        ("s->C3",    [(0,1),(0,2),(0,3),(1,2),(2,3),(3,1)]),
        ("C3->s",    [(0,1),(1,2),(2,0),(0,3),(1,3),(2,3)]),
        ("ST4",      [(0,1),(1,2),(2,0),(0,3),(1,3),(3,2)]), # wait: check degs of ST4!
    ]
    # Verify degs of ST4: 0->1,3 (2); 1->2,3 (2); 2->0 (1); 3->2 (1) -> sorted [1,1,2,2]!
    c_uM = [1, 0, 0, 0, 0, 0, 1, 1]

    for bname, barcs in t4_list:
        # Automorphisms of B for speedup
        badj = [0]*4
        for u, v in barcs:
            badj[u] |= (1 << v)
        auts = []
        for p in itertools.permutations(range(4)):
            ok = True
            for u in range(4):
                for v in range(4):
                    if ((badj[u] >> v) & 1) != ((badj[p[u]] >> p[v]) & 1):
                        ok = False; break
                if not ok: break
            if ok:
                auts.append(p)

        for m_arc in (True, False): # True: 6->7, False: non-edge {6,7}
            total = 0
            fails_uM = 0
            fails_ex = []
            for bm in itertools.product((0, 1, 2), repeat=8):
                # bm[2*i + j] is relation between b_i and m_j
                if not m_arc:
                    # alpha(D)<=2: no b_i non-adj to both m_0 and m_1
                    if any(bm[2*i] == 0 and bm[2*i+1] == 0 for i in range(4)):
                        continue
                # Canonicalize under auts of B (and if not m_arc, swap m0/m1)
                is_min = True
                for p in auts:
                    cand = tuple(bm[2*p[i] + j] for i in range(4) for j in range(2))
                    if cand < bm:
                        is_min = False; break
                if not is_min:
                    continue
                for aM in range(4):
                    # delta^-(m_j) >= 2
                    in0 = sum(1 for i in range(4) if bm[2*i] == 1) + (aM & 1)
                    in1 = (1 if m_arc else 0) + sum(1 for i in range(4) if bm[2*i+1] == 1) + ((aM >> 1) & 1)
                    if in0 < 2 or in1 < 2:
                        continue
                    total += 1
                    n = 8
                    adj = [0]*n
                    adj[0] |= (1 << 1)
                    adj[6] |= (1 << 0); adj[7] |= (1 << 0)
                    if aM & 1: adj[1] |= (1 << 6)
                    if (aM >> 1) & 1: adj[1] |= (1 << 7)
                    if m_arc: adj[6] |= (1 << 7)
                    for u, v in barcs:
                        adj[2+u] |= (1 << (2+v))
                    for i in range(4):
                        for j in range(2):
                            c = bm[2*i + j]
                            if c == 1: adj[2+i] |= (1 << (6+j))
                            elif c == 2: adj[6+j] |= (1 << (2+i))
                    qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
                    if not fast_wlqk_ge_half(n, qks_0, c_uM):
                        fails_uM += 1
                        if len(fails_ex) < 3:
                            fails_ex.append((aM, bm))
            mname = "K2(6->7)" if m_arc else "I2({6,7})"
            print(f"H_tilde(4,2) B={bname:5s} M^-={mname}: canonical={total:5d}, fails(w_u+w_M<=1/2)={fails_uM}")
            for ex in fails_ex:
                print(f"    FAIL ex: aM={ex[0]:02b}, bm={ex[1]}")

def audit_33_non_C3():
    m_shapes = {
        "T3": [(5,6), (5,7), (6,7)],
        "P3": [(5,6), (6,7)],
        "OutStar": [(5,6), (5,7)],
        "InStar": [(5,7), (6,7)],
        "K2+v": [(5,6)],
    }
    c_uM = [1, 0, 0, 0, 0, 1, 1, 1]
    for name, arcs in m_shapes.items():
        m_adj = {5:0, 6:0, 7:0}
        for u, v in arcs: m_adj[u] |= (1 << v)
        m_nonedges = []
        for i in range(3):
            for j in range(i+1, 3):
                if not ((m_adj[5+i] >> (5+j)) & 1) and not ((m_adj[5+j] >> (5+i)) & 1):
                    m_nonedges.append((i, j))
        total = 0
        fails = 0
        fails_ex = []
        for bm in itertools.product((0, 1, 2), repeat=9):
            r1 = bm[3:6] + bm[6:9] + bm[0:3]
            r2 = bm[6:9] + bm[0:3] + bm[3:6]
            if bm > r1 or bm > r2:
                continue
            bad = False
            for j1, j2 in m_nonedges:
                for i in range(3):
                    if bm[3*i + j1] == 0 and bm[3*i + j2] == 0:
                        bad = True; break
                if bad: break
            if bad:
                continue
            for aM in range(8):
                ok_din = True
                for j in range(3):
                    in_M = sum(1 for u, v in arcs if v == 5+j)
                    in_B = sum(1 for i in range(3) if bm[3*i + j] == 1)
                    in_a = (aM >> j) & 1
                    if in_M + in_B + in_a < 2:
                        ok_din = False; break
                if not ok_din:
                    continue
                total += 1
                n = 8
                adj = [0]*n
                adj[0] |= (1 << 1)
                for j in range(3):
                    adj[5+j] |= (1 << 0)
                    if (aM >> j) & 1: adj[1] |= (1 << (5+j))
                adj[2] |= (1 << 3); adj[3] |= (1 << 4); adj[4] |= (1 << 2)
                for u, v in arcs: adj[u] |= (1 << v)
                for i in range(3):
                    for j in range(3):
                        c = bm[3*i + j]
                        if c == 1: adj[2+i] |= (1 << (5+j))
                        elif c == 2: adj[5+j] |= (1 << (2+i))
                qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
                if not fast_wlqk_ge_half(n, qks_0, c_uM):
                    fails += 1
                    if len(fails_ex) < 3:
                        fails_ex.append((aM, bm))
        print(f"H_tilde(3,3) B=C3 M^-={name:7s}: canonical={total:5d}, fails(w_u+w_M<=1/2)={fails}")
        for ex in fails_ex:
            print(f"    FAIL ex: aM={ex[0]:03b}, bm={ex[1]}")

if __name__ == "__main__":
    audit_42()
    audit_33_non_C3()
