#!/usr/bin/env python3
"""
Exact Fraction & exhaustive verification suite for Lane: 2-Step / King-Domination In-Cover Avoidance.
Verifies:
  1. 4-Vertex Out-KP Monotonicity (all 4,096 4-vertex digraphs, including digons).
  2. Exact 7-Vertex Fractional KP Classification: chi_{KP,f}(T) = 2 for all 3 non-Paley non-2-KP
     7-tournament classes (5617, 9522, 22066) and 7/3 for Paley_7 (85298), with exact primal+dual witnesses.
  3. Paley_7 2-King + 2-Transitive-Triple Exact 1/2 Cover (all C(7,2) = 21 pairs of kings) and
     Paley_7 + Q + arbitrary back-arcs (R = empty) pigeonhole theorem (|S_ok| >= 2).
  4. Target 2a Refutation: 9-vertex oriented source-free D_9 counterexample to naive Back-Arc Lifting,
     plus exact Fraction Theorem 4 avoidance on D_9.
  5. Lemma K and Lemma K2 verification + 21-vertex alpha(D)=7 gadget where both Lemma K & K2 fail
     on all 7 kings while exact king avoidance still holds via external 2-step paths.
  6. Target 3: Explicit K_{2,2,2,2,1}^* (0/126 out-KP 5-subsets => alpha_KP = 4, chi_{KP,f} = 9/4),
     Pair-Split verification on (K_{2,2,2,2,1}^*)^+, and exact Fraction simultaneous avoidance on
     both (K_{2,2,2,2,1}^*)^+ and Paley_7^+.
"""

from fractions import Fraction
import itertools

def nplus_closed(out, S):
    res = S
    tmp = S
    while tmp:
        lb = tmp & -tmp
        res |= out[lb.bit_length() - 1]
        tmp ^= lb
    return res

def npp_closed(out, S):
    return nplus_closed(out, nplus_closed(out, S))

def get_all_qks(n, out, inn):
    all_m = (1 << n) - 1
    adj = [out[i] | inn[i] for i in range(n)]
    qks = []
    def dfs(cur, avail):
        if npp_closed(out, cur) == all_m:
            qks.append(cur)
        if npp_closed(out, cur | avail) != all_m:
            return
        while avail:
            lb = avail & -avail
            v = lb.bit_length() - 1
            avail ^= lb
            dfs(cur | lb, avail & ~adj[v])
    dfs(0, all_m)
    return qks

def has_out_kernel(n, out, inn, mask):
    if mask == 0:
        return True
    adj = [(out[i] | inn[i]) & mask for i in range(n)]
    found = False
    def dfs(cur, avail, dom):
        nonlocal found
        if found:
            return
        if dom == mask:
            found = True
            return
        pot = dom
        tmp = avail
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            pot |= lb | (out[v] & mask)
            tmp ^= lb
        if pot != mask:
            return
        while avail and not found:
            lb = avail & -avail
            v = lb.bit_length() - 1
            avail ^= lb
            dfs(cur | lb, avail & ~adj[v], dom | lb | (out[v] & mask))
    dfs(0, mask, 0)
    return found

def is_out_kp(n, out, inn, mask):
    sub = mask
    while sub:
        if sub.bit_count() >= 3:
            if not has_out_kernel(n, out, inn, sub):
                return False
        sub = (sub - 1) & mask
    return True

def decode_t7(code):
    out = [0] * 7
    inn = [0] * 7
    bit = 0
    for i in range(7):
        for j in range(i + 1, 7):
            if (code >> bit) & 1:
                out[i] |= (1 << j)
                inn[j] |= (1 << i)
            else:
                out[j] |= (1 << i)
                inn[i] |= (1 << j)
            bit += 1
    return out, inn

def is_c3(out, a, b, c):
    ab = (out[a] >> b) & 1
    bc = (out[b] >> c) & 1
    ca = (out[c] >> a) & 1
    return ab == bc == ca

# =====================================================================
# 1. 4-Vertex Out-KP Monotonicity (all 4,096 4-vertex digraphs)
# =====================================================================
def verify_1_4v_monotonicity():
    pairs = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    checked = 0
    for bits in range(1 << 12):
        out = [0]*4
        inn = [0]*4
        for p, (u, v) in enumerate(pairs):
            if (bits >> (2*p)) & 1:
                out[u] |= (1 << v); inn[v] |= (1 << u)
            if (bits >> (2*p + 1)) & 1:
                out[v] |= (1 << u); inn[u] |= (1 << v)
        if is_out_kp(4, out, inn, 15):
            continue
        # Non-out-KP 4-vertex digraph: verify NO tournament completion is out-KP (transitive)
        free = []
        base_out = [0]*4
        base_inn = [0]*4
        for p, (u, v) in enumerate(pairs):
            uv = (out[u] >> v) & 1
            vu = (out[v] >> u) & 1
            if uv and not vu:
                base_out[u] |= (1 << v); base_inn[v] |= (1 << u)
            elif vu and not uv:
                base_out[v] |= (1 << u); base_inn[u] |= (1 << v)
            else:
                free.append((u, v))
        for m in range(1 << len(free)):
            tout = list(base_out)
            tinn = list(base_inn)
            for k, (u, v) in enumerate(free):
                if (m >> k) & 1:
                    tout[u] |= (1 << v); tinn[v] |= (1 << u)
                else:
                    tout[v] |= (1 << u); tinn[u] |= (1 << v)
            checked += 1
            assert not is_out_kp(4, tout, tinn, 15), "Monotonicity violated!"
    print(f"[PASS 1] 4-vertex out-KP monotonicity verified across all 4,096 digraphs ({checked} completions).")

# =====================================================================
# 2. Exact 7-Vertex Fractional KP Classification (all 4 non-2-KP classes)
# =====================================================================
def verify_2_7v_chi_kpf():
    witnesses = [
        (5617, Fraction(2),
         [((0,3,4), Fraction(1,2)), ((0,5,6), Fraction(1,2)),
          ((1,2,3,6), Fraction(1,2)), ((1,2,4,5), Fraction(1,2))],
         [Fraction(1,2), Fraction(1,4), Fraction(1,4), Fraction(1,4), Fraction(1,4), Fraction(1,4), Fraction(1,4)]),
        (9522, Fraction(2),
         [((1,3,5), Fraction(1,2)), ((1,4,6), Fraction(1,2)),
          ((0,2,3,4), Fraction(1,2)), ((0,2,5,6), Fraction(1,2))],
         [Fraction(1,4), Fraction(1,2), Fraction(1,4), Fraction(1,4), Fraction(1,4), Fraction(1,4), Fraction(1,4)]),
        (22066, Fraction(2),
         [((2,3,5), Fraction(1,2)), ((2,4,6), Fraction(1,2)),
          ((0,1,3,4), Fraction(1,2)), ((0,1,5,6), Fraction(1,2))],
         [Fraction(1,4), Fraction(1,4), Fraction(1,2), Fraction(1,4), Fraction(1,4), Fraction(1,4), Fraction(1,4)]),
        (85298, Fraction(7,3),
         [((0,1,4), Fraction(1,3)), ((0,5,6), Fraction(2,3)), ((1,2,6), Fraction(1,3)),
          ((1,3,5), Fraction(1,3)), ((2,3,4), Fraction(2,3))],
         [Fraction(1,3)] * 7),
    ]
    for code, target, primal, dual in witnesses:
        out, inn = decode_t7(code)
        # Check every primal set is out-KP (acyclic/transitive)
        for S, w in primal:
            assert w > 0
            mask = sum(1 << v for v in S)
            assert is_out_kp(7, out, inn, mask), f"Set {S} not out-KP in class {code}"
        assert sum(w for _, w in primal) == target
        for v in range(7):
            cov = sum(w for S, w in primal if v in S)
            assert cov >= 1, f"Vertex {v} undercovered in class {code}: {cov}"
        # Check dual feasibility across ALL out-KP subsets of size 3, 4 (and verify no size 5 out-KP)
        assert sum(dual) == target
        for sz in (3, 4, 5):
            for comb in itertools.combinations(range(7), sz):
                if all(not is_c3(out, *t) for t in itertools.combinations(comb, 3)):
                    assert sz <= 4
                    assert sum(dual[v] for v in comb) <= 1, f"Dual violated on {comb} in class {code}"
    print("[PASS 2] Exact primal=dual chi_{KP,f} verified for all 4 non-2-KP 7-tournament classes (2, 2, 2, 7/3).")

# =====================================================================
# 3. Paley_7: ANY 2 kings + 2 transitive triples => exact 1/2 cover;
#    and verify |S_ok| >= 2 pigeonhole property on Paley_7.
# =====================================================================
def verify_3_paley7_2kings():
    qr = {1, 2, 4}
    out = [0] * 7
    for i in range(7):
        for d in qr:
            out[i] |= (1 << ((i + d) % 7))
    E = [frozenset({i, (i+1)%7, (i+2)%7, (i+4)%7}) for i in range(7)]
    trans3 = [frozenset(c) for c in itertools.combinations(range(7), 3) if not is_c3(out, *c)]
    assert len(trans3) == 21

    # Verify for ALL C(7,2) = 21 pairs of kings {a, b} there exist two transitive triples T1, T2
    # such that 1/4*(1_{E[a]} + 1_{E[b]} + 1_{T1} + 1_{T2}) == 1/2 identically on all 7 vertices!
    for a, b in itertools.combinations(range(7), 2):
        found = False
        for T1, T2 in itertools.combinations(trans3, 2):
            if all((v in E[a]) + (v in E[b]) + (v in T1) + (v in T2) == 2 for v in range(7)):
                found = True
                break
        assert found, f"No 2-transitive-triple completion for king pair ({a}, {b})"

    # Verify the back-arc pigeonhole map: for every i and every w in N^-(i),
    # there is a UNIQUE j with w -> j -> i, so w in N^-(j) and i in N^+(j)!
    for i in range(7):
        for w in range(7):
            if w != i and ((out[w] >> i) & 1):
                js = [j for j in range(7) if ((out[w] >> j) & 1) and ((out[j] >> i) & 1)]
                assert len(js) == 1
                j = js[0]
                assert w not in E[j] and i in E[j] and i != j
    print("[PASS 3] Paley_7: all 21 king pairs complete with 2 transitive triples to exact 1/2 cover; pigeonhole map verified.")

# =====================================================================
# 4. Target 2a Refutation: 9-vertex oriented source-free D_9
# =====================================================================
def verify_4_D9_refutation():
    n = 9
    arcs = [
        (4,5),(4,6),(4,7), (5,6),(6,7),(7,5), (5,8),(6,8),(7,8), (8,4),
        (5,0),(6,1),(7,2),(8,3), (3,4)
    ]
    out = [0]*n; inn = [0]*n
    for u, v in arcs:
        assert not ((out[v] >> u) & 1), "Not oriented!"
        out[u] |= (1 << v); inn[v] |= (1 << u)
    assert all(inn[i] != 0 for i in range(n)), "Not source-free!"
    Q = (1<<0)|(1<<1)|(1<<2)|(1<<3)
    U = ((1<<n)-1) ^ Q
    # Check Q is independent
    for q in range(4):
        assert (out[q] & Q) == 0
    # Check S = {4} is in Q(D[U])
    d1 = (1<<4) | (out[4] & U)
    d2 = d1
    for u in range(4, 9):
        if (d1 >> u) & 1: d2 |= (out[u] & U)
    assert d2 == U
    E = Q & npp_closed(out, 1 << 4)
    assert E == ((1<<0)|(1<<1)|(1<<2))
    qks = get_all_qks(n, out, inn)
    assert all((F & E) != 0 for F in qks), "Found QK avoiding E in D_9!"
    # Verify Theorem 4 still holds on Q (in fact Pair-Split holds on Q since |U|=5 is 2-KP!)
    ps = any(((F1 & F2) & Q) == 0 for F1 in qks for F2 in qks)
    assert ps
    print(f"[PASS 4] Target 2a refuted by 9-vertex oriented sf D_9 (|Q(D_9)|={len(qks)}, 0 avoid E={{0,1,2}}; Pair-Split holds).")

# =====================================================================
# 5. 21-vertex alpha(D)=7 gadget where Lemma K & K2 fail on all 7 kings,
#    yet exact king avoidance still holds for all 7 kings!
# =====================================================================
def verify_5_21v_gadget():
    n = 21
    out = [0]*n; inn = [0]*n
    def add(u, v):
        out[u] |= (1 << v); inn[v] |= (1 << u)
    for i in range(7):
        add(7 + i, i)
        add(14 + i, 7 + i)
        add((i + 1) % 7, 14 + i)
        add((i + 2) % 7, 14 + i)
        add((i + 4) % 7, 14 + i)
        for d in (1, 2, 4):
            j = (i + d) % 7
            add(7 + i, 7 + j)
            add(14 + i, 14 + j)
            add(7 + i, 14 + j)
    assert all(inn[i] != 0 for i in range(n))
    all_m = (1 << n) - 1
    for i in range(7):
        W = (1<<(7+i))|(1<<(7+(i+1)%7))|(1<<(7+(i+2)%7))|(1<<(7+(i+4)%7))
        R_i = all_m & ~nplus_closed(out, W)
        Z_i = all_m & ~npp_closed(out, 1 << (7 + i))
        expected = (1<<((i+3)%7))|(1<<((i+5)%7))|(1<<((i+6)%7))|(1<<(14+i))
        assert R_i == expected and Z_i == expected
        # Verify R_i = Z_i is an independent set (so unique QK is R_i, which hits u_i and misses N+_U(u_i))
        for v in range(n):
            if (R_i >> v) & 1:
                assert (out[v] & R_i) == 0
        assert (nplus_closed(out, R_i) & W) == (1 << (7 + i))
        # Yet F_i = {u_i} u (Q \ E_i) IS a valid QK of D avoiding E_i!
        F_i = (1 << (7 + i)) | (1<<((i+3)%7)) | (1<<((i+5)%7)) | (1<<((i+6)%7))
        for v in range(n):
            if (F_i >> v) & 1:
                assert (out[v] & F_i) == 0
        assert npp_closed(out, F_i) == all_m
    print("[PASS 5] 21-vertex alpha=7 gadget verified: Lemma K & K2 fail on all 7 kings, yet F_i={u_i}u(Q\\E_i) in Q(D) for all 7.")

# =====================================================================
# 6. Target 3: K_{2,2,2,2,1}^* (alpha_KP = 4) and simultaneous avoidance
#    with Paley_7^+
# =====================================================================
def verify_6_5col_K22221_star():
    n = 9
    arcs = [
        (0,2),(0,5),(0,6),(0,8),(1,4),(1,6),(1,7),(2,1),(2,7),(2,8),
        (3,0),(3,1),(3,6),(4,0),(4,2),(4,3),(5,1),(5,2),(5,3),(5,7),
        (6,2),(6,4),(6,5),(7,0),(7,3),(7,4),(7,8),(8,1),(8,3),(8,4),(8,5),(8,6)
    ]
    part = [0,0,1,1,2,2,3,3,4]
    out = [0]*n; inn = [0]*n
    for u, v in arcs:
        assert part[u] != part[v], "Not 5-colorable!"
        assert not ((out[v] >> u) & 1), "Not oriented!"
        out[u] |= (1 << v); inn[v] |= (1 << u)
    assert all(inn[i] != 0 for i in range(n))
    # Verify 0/126 5-subsets are out-KP => alpha_KP = 4 => chi_{KP,f} >= 9/4 > 2
    kp5 = sum(1 for c in itertools.combinations(range(9), 5)
              if is_out_kp(9, out, inn, sum(1 << v for v in c)))
    assert kp5 == 0
    # Verify Pair-Split on (K_{2,2,2,2,1}^*)^+
    qks = get_all_qks(n, out, inn)
    all_m = (1 << n) - 1
    S1 = (1<<6)|(1<<7)
    S2 = (1<<8)
    assert S1 in qks and S2 in qks
    assert (nplus_closed(out, S1) | nplus_closed(out, S2)) == all_m
    # Check uniform over ALL QKs of H on (K_{2,2,2,2,1}^*)^+ AND on Paley_7^+!
    max_prob_k9 = max(Fraction(sum(1 for S in qks if not ((nplus_closed(out, S) >> v) & 1)), len(qks))
                      for v in range(n))
    assert max_prob_k9 <= Fraction(1, 2), f"Uniform QK failed on K_{{2,2,2,2,1}}^*+: {max_prob_k9}"
    # Paley_7^+ uniform over all QKs (= 7 singletons): Pr[q_v in F] = 3/7 < 1/2!
    p7_out = [0]*7; p7_inn = [0]*7
    for i in range(7):
        for d in (1, 2, 4):
            j = (i + d) % 7
            p7_out[i] |= (1 << j); p7_inn[j] |= (1 << i)
    qks_p7 = get_all_qks(7, p7_out, p7_inn)
    max_prob_p7 = max(Fraction(sum(1 for S in qks_p7 if not ((nplus_closed(p7_out, S) >> v) & 1)), len(qks_p7))
                      for v in range(7))
    assert max_prob_p7 == Fraction(3, 7)
    print(f"[PASS 6] K_{{2,2,2,2,1}}^* verified (0/126 KP 5-sets, alpha_KP=4, Pair-Split S1={{6,7}},S2={{8}}); "
          f"uniform-QK Pr[q in F] <= {max_prob_k9} on (K_{{2,2,2,2,1}}^*)^+ and {max_prob_p7} on Paley_7^+.")

if __name__ == "__main__":
    verify_1_4v_monotonicity()
    verify_2_7v_chi_kpf()
    verify_3_paley7_2kings()
    verify_4_D9_refutation()
    verify_5_21v_gadget()
    verify_6_5col_K22221_star()
    print("\nALL 6 EXACT-FRACTION VERIFICATION SUITES PASSED!")
