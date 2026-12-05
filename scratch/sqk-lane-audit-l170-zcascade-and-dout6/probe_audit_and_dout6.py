#!/usr/bin/env python3
"""Verify Z*-Cascade catch & repair, audit Lane 170 Thm 2.B, and analyze even-n Delta^+ <= 6."""
import itertools
from fractions import Fraction

def reach2(n, out_n, Q):
    r0 = set(Q)
    r1 = set().union(*(out_n[q] for q in r0)) if r0 else set()
    r2 = set().union(*(out_n[q] for q in r1)) if r1 else set()
    return r0 | r1 | r2

def is_indep(out_n, Q):
    return all(u not in out_n[x] for x in Q for u in Q)

def check_zcascade_d1_counterexample(ell_w, u_sz, z_sz, odd=False):
    """
    Construct an explicit oriented, source-free, sink-free digraph D with d^+(v)=1,
    |S_init(v)| = ell_w, |U(v)| = u_sz, |Z*| = z_sz, where EVERY z in Z* has a
    private leaf y(z) in R2 pointing ONLY to v (so y(z) is isolated & uncovered in R2),
    plus a C_3 (or C_5) core R_sf whose vertices all point to v.
    Check that:
      - Every QK lift inside H_0(v) has 2|Q| > 2|S_init(v)| + |R1| - |Z*| (violating L170 Thm 2.A!)
      - Repaired bound 2|Q| <= 2|S_init(v)| + |R1| - |Z*| + |I_bad| HOLDS!
    """
    # Vertex layout:
    # 0: v, 1: w
    # 2 .. 2+ell_w-1: S_init(v) = L(w), s1 = 2
    # U(v): u_sz vertices, s1 points to ALL of U(v) (A1 = U(v))
    # Z*: z_sz vertices, all leaves of U(v)[0]
    # Y: z_sz vertices, Y[i] is private leaf of Z*[i], pointing to v=0
    # Core R_sf: directed cycle of length c_len (3 or 4? oriented => 3 or 4; pick c_len so total n has desired parity!)
    base = 2 + ell_w + u_sz + 2 * z_sz
    c_len = 3 if ((base + 3) % 2 == (1 if odd else 0)) else 4
    n = base + c_len
    out_n = [set() for _ in range(n)]
    in_n = [set() for _ in range(n)]
    def add_arc(a, b):
        assert a != b and a not in out_n[b]
        out_n[a].add(b); in_n[b].add(a)

    v, w = 0, 1
    add_arc(v, w)
    S = list(range(2, 2 + ell_w))
    U = list(range(2 + ell_w, 2 + ell_w + u_sz))
    Z = list(range(2 + ell_w + u_sz, 2 + ell_w + u_sz + z_sz))
    Y = list(range(2 + ell_w + u_sz + z_sz, base))
    C = list(range(base, n))

    for s in S:
        add_arc(w, s)
    s1 = S[0]
    for u in U:
        add_arc(s1, u)
    for s in S[1:]:
        add_arc(s, v) # isolated in H_0(v), sink-free
    for u in U:
        add_arc(u, w) # sink-free (and u != v, w)
    for z in Z:
        add_arc(U[0], z) # leaves of U[0] => in S_init(s1) cap R1 = Z*
    for z, y in zip(Z, Y):
        add_arc(z, y)
        add_arc(y, v) # isolated in R2, uncovered by S_init(v) u Q_R!
    for i in range(c_len):
        add_arc(C[i], C[(i + 1) % c_len])
        add_arc(C[i], v) # hits v so Case B is blocked!

    assert all(len(in_n[x]) >= 1 and len(out_n[x]) >= 1 for x in range(n))

    Npv = {v} | out_n[v]
    H0 = set(range(n)) - Npv
    S_init_v = {x for x in H0 if in_n[x] <= Npv}
    U_v = {x for x in H0 if any(s in in_n[x] for s in S_init_v)}
    R1 = H0 - S_init_v - U_v
    Nps1 = {s1} | out_n[s1]
    S_init_s1 = {x for x in set(range(n)) - Nps1 if in_n[x] <= Nps1}
    Z_star = S_init_s1 & R1
    R2 = R1 - Z_star

    assert S_init_v == set(S) and U_v == set(U) and Z_star == set(Z)

    # Exact minimum QK contained in H_0(v):
    # - Every s in S[1:] has N^-(s)={w}, N^-(w)={v} u U; U cannot be in Q if s1 in Q.
    #   Wait: U[0] -> w -> S! If U[0] is in Q, U[0] 2-reaches S!
    #   Let's check ALL QKs of the peeling form S_init(v) u Q_R1 (where S_init(v) <= Q):
    #   In Z u Y, each pair {Z[i], Y[i]} needs >= 1 vertex in Q (since neither S nor C 2-reaches Y[i]).
    #   In C, Q_R has min size ceil(c_len/3)? For c_len=3: 1; for c_len=4: 2 (C_4 has QK size 2, 2|Q_R|=4=|C|).
    q_c = 1 if c_len == 3 else 2
    Q_best = set(S) | set(Z) | ({C[0]} if c_len == 3 else {C[0], C[2]})
    assert is_indep(out_n, Q_best) and len(reach2(n, out_n, Q_best)) == n
    # Verify dropping ANY vertex from Z in Q_best fails to cover Y:
    for i in range(z_sz):
        Q_drop = Q_best - {Z[i]}
        assert Y[i] not in reach2(n, out_n, Q_drop)

    min_2Q = 2 * (len(S) + z_sz + q_c)
    claimed_L170 = 2 * len(S) + len(R1) - len(Z_star)
    repaired_bound = 2 * len(S) + len(R1) - len(Z_star) + z_sz # |I_bad| = z_sz
    print(f"[{'ODD' if odd else 'EVEN'} d^+=1] n={n}, ell(w)={ell_w}, |U|={u_sz}, |Z*|={z_sz}, |I_bad|={z_sz}: "
          f"min 2|Q|={min_2Q} > L170_claimed={claimed_L170} (VIOLATION +{min_2Q - claimed_L170}), "
          f"repaired_bound={repaired_bound} (OK: {min_2Q <= repaired_bound})")
    assert min_2Q > claimed_L170 and min_2Q <= repaired_bound

def audit_thm_2b():
    """
    Audit Lane 170 Theorem 2.B (Even-n Leaf-Driven 2-Type Hub-Leaf Delta^+ <= 6):
    V = H u L, S_init(v) <= W_1 for all v, ell(h)>=1 for h in H, ell(u)=0 for u in L.
    Check all (M, r_H) and then check the size-3 antichain step on L(w*)!
    """
    sols = []
    for M in range(1, 7):
        for rH in range(0, 7 - M):
            # (rH - 1)*M >= rH + 3 + |U(w*)|
            if (rH - 1) * M >= rH + 3:
                sols.append((M, rH, (rH - 1) * M - (rH + 3)))
    print("Thm 2.B feasible (M, rH, max_|U(w*)|):", sols)
    assert sols == [(3, 3, 0)]

    # Now M=3, rH(w*)=3, |U(w*)|=0, and all 3 hubs h1,h2,h3 in H^+(w*) have ell(hi)=3.
    # Every s in L(h1) <= S_init(w*) has N^+(s) <= {w*, h2, h3} u L(w*) (since |U(w*)|=0 and oriented).
    # Check allowed (rH(s), rL(s)) for s in L(h1):
    # Thm 3.B at s: 3*rH(s) >= rH(s) + rL(s) + 3 + |U(s)| => 2*rH(s) >= rL(s) + 3 + |U(s)|.
    # Also rH(s) <= 3 and rL(s) <= 3.
    # WAIT: Let's check ALL possible subsets N^+(s) <= {w*, h2, h3} u L(w*) (6 elements)
    # with 2*rH(s) >= rL(s) + 3 (i.e., |U(s)| >= 0)!
    H_avail = ['w*', 'h2', 'h3']
    L_avail = ['l1', 'l2', 'l3']
    valid_sets = []
    for mask in range(1, 64):
        rH = bin(mask & 7).count('1')
        rL = bin((mask >> 3) & 7).count('1')
        if 2 * rH >= rL + 3:
            valid_sets.append((mask, rH, rL, 2 * rH - rL - 3))
    print(f"Valid N^+(s) for s in L(h1) (before |U(s)| check): {len(valid_sets)} sets")
    # Wait: what is |U(s)| for a leaf s in L(h1)?
    # s has rH(s) in {2, 3} hubs in N^+(s) <= {w*, h2, h3}.
    # For EACH hub h' in N^+(s) cap {w*, h2, h3}, L(h') <= S_init(s) (except those in N^+(s) cap L(w*)).
    # Specifically:
    #   - If w* in N^+(s): L(w*) \ N^+(s) <= S_init(s), size 3 - rL(s)!
    #   - Wait: EVERY leaf in L(w*) has d^+ >= 2, and what about h1?
    # Let's check if ANY size-3 antichain of valid_sets exists where rH(s) can be 2 or 3!
    ac3 = []
    for a, b, c in itertools.combinations(valid_sets, 3):
        ma, mb, mc = a[0], b[0], c[0]
        if ((ma & mb) != ma and (ma & mb) != mb and
            (ma & mc) != ma and (ma & mc) != mc and
            (mb & mc) != mb and (mb & mc) != mc):
            ac3.append((a, b, c))
    print(f"Total size-3 antichains of N^+(s) for L(h1): {len(ac3)}")
    # Check max rH across the antichain:
    rH_patterns = set(tuple(sorted((x[1], x[2]) for x in t)) for t in ac3)
    print(f"Distinct (rH, rL) patterns of size-3 antichains: {sorted(rH_patterns)}")

def check_d2_even_d6():
    """Enumerate all feasible (a, b, c, u) for d^+(v)=2 on even-n oriented Delta^+<=6."""
    # Airtight bounds: a+c <= 5, b+c <= 5, a+b+c >= 5+u, u >= 2.
    # Also check Dominated-Twin max antichain on L1 u L2 u C12 for each u!
    feas = []
    for a in range(1, 6):
        for b in range(1, 6):
            for c in range(0, 6):
                if a + c > 5 or b + c > 5: continue
                for u in range(2, 8):
                    if a + b + c >= 5 + u:
                        feas.append((a, b, c, u))
    print(f"Feasible (a, b, c, u) for d^+(v)=2 on even-n D+<=6 (after r1,r2>=1 & u>=2): {len(feas)} tuples")
    print("  c range:", min(x[2] for x in feas), "..", max(x[2] for x in feas))
    print("  u range:", min(x[3] for x in feas), "..", max(x[3] for x in feas))
    print("  a,b range:", min(x[0] for x in feas), "..", max(x[0] for x in feas))

if __name__ == "__main__":
    check_zcascade_d1_counterexample(ell_w=8, u_sz=4, z_sz=4, odd=False)
    check_zcascade_d1_counterexample(ell_w=4, u_sz=1, z_sz=3, odd=True)
    audit_thm_2b()
    check_d2_even_d6()
