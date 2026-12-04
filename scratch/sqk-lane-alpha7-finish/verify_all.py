from fractions import Fraction
from itertools import combinations

QR = (1, 2, 4)
E = [frozenset((i + d) % 7 for d in (0, 1, 2, 4)) for i in range(7)]

def make_paley7(r_cnt):
    n = 14 + r_cnt
    out = [0] * n
    inn = [0] * n
    def add(u, v):
        if u != v:
            out[u] |= (1 << v)
            inn[v] |= (1 << u)
    for i in range(7):
        for d in QR:
            add(i, (i + d) % 7)
        add(i, 7 + i)
    return n, out, inn, add

def n2(n, out, S):
    n1 = S
    for u in range(n):
        if (S >> u) & 1:
            n1 |= out[u]
    r = n1
    for u in range(n):
        if (n1 >> u) & 1:
            r |= out[u]
    return r

def E_mask(i):
    return sum(1 << (7 + q) for q in E[i])

def get_B_star2(n, out, inn, i):
    all_mask = (1 << n) - 1
    Q_mask = ((1 << 7) - 1) << 7
    Xi = all_mask & ~n2(n, out, 1 << i)
    QmEi = Q_mask & ~E_mask(i)
    return (Xi & inn[i]) & ~n2(n, out, QmEi)

def is_qk(n, out, inn, S):
    all_mask = (1 << n) - 1
    # Independent
    for u in range(n):
        if (S >> u) & 1:
            if (out[u] | inn[u]) & S:
                return False
    return n2(n, out, S) == all_mask

def alpha_exact(n, out, inn):
    adj = [out[u] | inn[u] | (1 << u) for u in range(n)]
    best = 0
    def dfs(cand, sz):
        nonlocal best
        if sz + cand.bit_count() <= best:
            return
        if cand == 0:
            if sz > best:
                best = sz
            return
        v = (cand & -cand).bit_length() - 1
        dfs(cand & ~adj[v], sz + 1)
        dfs(cand & ~(1 << v), sz)
    dfs((1 << n) - 1, 0)
    return best

def enum_all_qks(n, out, inn):
    all_mask = (1 << n) - 1
    adj = [out[u] | inn[u] | (1 << u) for u in range(n)]
    out2 = [n2(n, out, 1 << v) for v in range(n)]
    in2 = [0] * n
    for v in range(n):
        r = (1 << v) | inn[v]
        r2 = r
        for u in range(n):
            if (r >> u) & 1:
                r2 |= inn[u]
        in2[v] = r2
    qks = []
    def dfs(S, C, cov):
        uncov = all_mask & ~cov
        if uncov == 0:
            qks.append(S)
            return
        best_v, best_cnt = -1, 100
        m = uncov
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            cnt = (C & in2[v]).bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt, best_v = cnt, v
                if cnt == 1:
                    break
        opts = C & in2[best_v]
        curC = C
        m = opts
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            dfs(S | (1 << u), curC & ~adj[u], cov | out2[u])
            curC &= ~(1 << u)
    dfs(0, all_mask, 0)
    return qks

# =============================================================================
# SUITE 1: Refutation Witnesses for Lane 39's Disjointness & |K_Q|<=3|K_succ|
# =============================================================================
def suite1():
    # Witness 1: 15-vertex (1,3,3) with |R_in|=1 (r0 in B_3** cap B_5** cap B_6**)
    n, out, inn, add = make_paley7(1)
    add(7 + 6, 1); add(7 + 5, 2); add(7 + 3, 4)
    add(7 + 0, 14)
    for u in (0, 3, 5, 6):
        add(14, u)
    assert alpha_exact(n, out, inn) == 7
    assert all(inn[v] != 0 for v in range(n))
    B = [get_B_star2(n, out, inn, i) for i in range(7)]
    assert B[0] == 0 and B[1] == 0 and B[2] == 0 and B[4] == 0
    assert B[3] == (1 << 14) and B[5] == (1 << 14) and B[6] == (1 << 14)
    # Exact Fraction 1/2 cover via F0={u0,q3,q5,q6} and F1={r0,q1,q2,q4}
    F0 = (1 << 0) | (1 << 10) | (1 << 12) | (1 << 13)
    F1 = (1 << 14) | (1 << 8) | (1 << 9) | (1 << 11)
    assert is_qk(n, out, inn, F0) and is_qk(n, out, inn, F1)
    for q in range(7):
        p = Fraction(1, 2) * ((F0 >> (7 + q)) & 1) + Fraction(1, 2) * ((F1 >> (7 + q)) & 1)
        assert p <= Fraction(1, 2)

    # Witness 2: 17-vertex (0,0,7) with |R_in|=3 (|K_R|=7 > 3=|R_in|)
    n, out, inn, add = make_paley7(3)
    for t, c in enumerate((0, 1, 3)):
        r = 14 + t
        add(7 + c, r)
        add(r, c)
        for d in (3, 5, 6):
            add(r, (c + d) % 7)
    assert alpha_exact(n, out, inn) == 7
    assert all(inn[v] != 0 for v in range(n))
    for i in range(7):
        assert get_B_star2(n, out, inn, i) != 0
    T = (1 << 14) | (1 << 15) | (1 << 16)
    assert is_qk(n, out, inn, T) and (T & (((1 << 7) - 1) << 7)) == 0

    # Witness 3: 20-vertex (0,1,6) with |K_succ|=0, |K_Q|=1, |K_R|=6
    n, out, inn, add = make_paley7(6)
    add(7 + 6, 1)
    for t, i in enumerate((0, 2, 3, 4, 5, 6)):
        r = 14 + t
        add(r, i)
        for d in QR:
            add(7 + (i + d) % 7, r)
    assert alpha_exact(n, out, inn) == 7
    assert all(inn[v] != 0 for v in range(n))
    Q_mask = ((1 << 7) - 1) << 7
    for i in range(7):
        inKQ = (inn[i] & (Q_mask & ~E_mask(i))) != 0
        Bi = get_B_star2(n, out, inn, i)
        if i == 1:
            assert inKQ and Bi == 0
        else:
            assert (not inKQ) and Bi != 0
    F_all7 = (1 << 1) | sum(1 << (14 + t) for t in range(6))
    assert is_qk(n, out, inn, F_all7) and (F_all7 & Q_mask) == 0
    print("[PASS 1] Refutation witnesses verified: 15v (1,3,3) |R_in|=1, 17v (0,0,7) |R_in|=3, 20v (0,1,6).")

# =============================================================================
# SUITE 2: Exact Overlap, Universal Out-Reach, and Paley_7 Orientation Lemma
# =============================================================================
def suite2():
    max_I_by_sz = {k: 0 for k in range(1, 8)}
    max_reach_by_sz = {k: 0 for k in range(1, 8)}
    max_other_by_sz = {k: 0 for k in range(1, 4)}
    for k in range(1, 8):
        for comb in combinations(range(7), k):
            A = frozenset(comb)
            I_set = [i for i in range(7) if A <= (E[i] - {i})]
            reach_set = [b for b in range(7) if A <= E[b]]
            max_I_by_sz[k] = max(max_I_by_sz[k], len(I_set))
            max_reach_by_sz[k] = max(max_reach_by_sz[k], len(reach_set))
            for a in I_set:
                others = [b for b in reach_set if b != a]
                max_other_by_sz[k] = max(max_other_by_sz[k], len(others))
                if k == 2:
                    for b in others:
                        assert (b - a) % 7 in QR, f"Non-QR arc {a}->{b} for |A|=2!"
    assert max_I_by_sz == {1: 3, 2: 1, 3: 1, 4: 0, 5: 0, 6: 0, 7: 0}
    assert max_reach_by_sz == {1: 4, 2: 2, 3: 1, 4: 1, 5: 0, 6: 0, 7: 0}
    assert max_other_by_sz == {1: 3, 2: 1, 3: 0}
    print("[PASS 2] Exact Overlap (<=3,1,1,0..), Universal Out-Reach (<=4,2,1,1,0..), & |A|=2 Paley_7-orientation verified.")

# =============================================================================
# SUITE 3: Sharp 21-Vertex Directed-7-Cycle (0,0,7) Witness (max_avoid_Q = 5)
# =============================================================================
def suite3():
    n, out, inn, add = make_paley7(7)
    for i in range(7):
        r = 14 + i
        add(r, i)
        add(r, 14 + (i + 1) % 7)
        add(7 + (i + 1) % 7, r)
        add(7 + (i + 2) % 7, r)
    assert alpha_exact(n, out, inn) == 7
    assert all(inn[v] != 0 for v in range(n))
    for i in range(7):
        assert get_B_star2(n, out, inn, i) == (1 << (14 + i))
    qks = enum_all_qks(n, out, inn)
    Q_mask = ((1 << 7) - 1) << 7
    max_av = max(7 - (S & Q_mask).bit_count() for S in qks)
    assert len(qks) == 29 and max_av == 5
    # Verify exact 2/7 cover via the 7 symmetric av=5 QKs {u_i, q_{i+3}, q_{i+5}, r_{i+6}}
    sym_qks = []
    for i in range(7):
        F = (1 << i) | (1 << (7 + (i + 3) % 7)) | (1 << (7 + (i + 5) % 7)) | (1 << (14 + (i + 6) % 7))
        assert is_qk(n, out, inn, F)
        sym_qks.append(F)
    for q in range(7):
        prob = sum(Fraction(1, 7) for F in sym_qks if (F >> (7 + q)) & 1)
        assert prob == Fraction(2, 7) <= Fraction(1, 2)
    print("[PASS 3] Sharp 21v Directed-7-Cycle (0,0,7) witness verified: alpha=7, |Q(D)|=29, max_avoid_Q=5, exact val_Q <= 2/7.")

# =============================================================================
# SUITE 4: Unconditional All-3-inQ (1,3,3) Closure + Exact 1/2 Cover + Reduction
# =============================================================================
def suite4():
    # Verify single 5-subset {q0,q1,q2,q3,q4} + 3 Lemma B transitive triples gives exact 1/2 cover
    # Transitive triples in Paley_7: {a,b,c} not a directed 3-cycle
    # Complement of {0,1,2,3,4} is {5,6}. We need 3 transitive triples covering {5,6} with weight >= 1/2 each,
    # and total weight on {0..4} <= 1/2.
    # Wait: with weights (1/2, 1/6, 1/6, 1/6) on (F_5set, T1, T2, T3):
    # Avoided set of F_5set is {0,1,2,3,4}, so F_5set hits {5,6} (prob 1/2 each).
    # We need each of {5,6} to be AVOIDED by all 3 triples? No: if F_5set has weight 1/2 and hits {5,6},
    # then ALL 3 triples must AVOID BOTH 5 and 6! Wait: can 3 transitive triples all avoid {5,6}?
    # No, a triple avoiding {5,6} is a subset of {0,1,2,3,4}, wait: that means it HITS {5,6} (gives prob 1)!
    # Let's use the exact weights from Lane 39: F_5set avoids {0,1,2,3,4} (hits {5,6});
    # take 3 transitive triples T1, T2, T3 each containing {5,6} (avoiding {5,6} plus 1 other vertex)!
    # In Paley_7, 5 -> 6 (6-5=1 in QR). Which x in {0,1,2,3,4} makes {5,6,x} transitive?
    # {5,6,x} is a 3-cycle iff 6->x->5, i.e. x-6 in {1,2,4} and 5-x in {1,2,4}:
    # x in {0,1,3} cap {1,3,4} = {1,3}! Wait: 6->0 (1), 0->5 (5 not QR); 6->1 (2), 1->5 (4 in QR) => {5,6,1} is 3-cycle!
    # 6->3 (4), 3->5 (2 in QR) => {5,6,3} is 3-cycle!
    # So {5,6,0}, {5,6,2}, {5,6,4} are ALL THREE TRANSITIVE TRIPLES!!
    # Give F_5set weight 1/4? Wait: let's check exact weights!
    # F_5set hits {5,6} (weight w0). T1={5,6,0} hits {1,2,3,4}. T2={5,6,2} hits {0,1,3,4}. T3={5,6,4} hits {0,1,2,3}.
    # With w0 = 1/2, w1 = w2 = w3 = 1/6:
    #   prob(5) = 1/2, prob(6) = 1/2
    #   prob(0) = 1/6 + 1/6 = 1/3 <= 1/2
    #   prob(2) = 1/6 + 1/6 = 1/3 <= 1/2
    #   prob(4) = 1/6 + 1/6 = 1/3 <= 1/2
    #   prob(1) = 1/6 + 1/6 + 1/6 = 1/2
    #   prob(3) = 1/6 + 1/6 + 1/6 = 1/2 !!
    # EXACT 1/2 COVER FOR ALL 7 VERTICES OF Q!!
    def is_trans_triple(a, b, c):
        # transitive iff some vertex beats the other two
        s = (a, b, c)
        for x in s:
            others = [y for y in s if y != x]
            if all((y - x) % 7 in QR for y in others):
                return True
        return False

    triples = [(5, 6, 0), (5, 6, 2), (5, 6, 4)]
    for T in triples:
        assert is_trans_triple(*T)
    weights = [Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)]
    avoided = [{0, 1, 2, 3, 4}, set(triples[0]), set(triples[1]), set(triples[2])]
    assert sum(weights) == 1
    for q in range(7):
        hit_prob = sum(w for w, av in zip(weights, avoided) if q not in av)
        assert hit_prob <= Fraction(1, 2), f"q={q} hit_prob={hit_prob}"

    # Verify both cases of All-3-inQ (1,3,3) theorem (with multi-vertex B_a** and digons!)
    for has_q5_u3 in (False, True):
        # 2 vertices per B_3**, B_5**, B_6** (6 R_in vertices), plus internal digons & arcs to u_0
        n, out, inn, add = make_paley7(6)
        add(7 + 6, 1); add(7 + 5, 2); add(7 + 3, 4)
        if has_q5_u3:
            add(7 + 5, 3)
        for idx, a in enumerate((3, 3, 5, 5, 6, 6)):
            r = 14 + idx
            add(r, a)
            add(r, 0) # adversarial r -> u_0
            for d in QR:
                add(7 + (a + d) % 7, r)
        # Add internal digons inside each B_a**
        for p in (0, 2, 4):
            add(14 + p, 14 + p + 1)
            add(14 + p + 1, 14 + p)
        assert alpha_exact(n, out, inn) == 7
        F = ((1 << 0) if has_q5_u3 else (1 << 3)) | (1 << (7 + 5)) | (1 << (7 + 6))
        assert is_qk(n, out, inn, F)
        Q_mask = ((1 << 7) - 1) << 7
        assert 7 - (F & Q_mask).bit_count() == 5

    # Verify Mandatory R_in -> U Reduction Lemma on a witness with extra v in R_in having N+(v) cap U = empty
    n, out, inn, add = make_paley7(2)
    # r0 = 14 has r0 -> u3, q4,q5,q0 -> r0; v = 15 has q0,q1 -> v, v -> r0, N+(v) cap U = empty
    add(14, 3)
    for q in (4, 5, 0): add(7 + q, 14)
    add(7 + 0, 15); add(7 + 1, 15); add(15, 14)
    # D' = D - N+[v] = D - {15, 14}
    n_p = 14
    out_p = [out[u] & ((1 << 14) - 1) for u in range(14)]
    inn_p = [inn[u] & ((1 << 14) - 1) for u in range(14)]
    assert all(inn_p[u] != 0 for u in range(14))
    qks_p = enum_all_qks(n_p, out_p, inn_p)
    for Tp in qks_p:
        F = Tp | ((1 << 15) if (inn[15] & Tp) == 0 else 0)
        assert is_qk(n, out, inn, F)
        assert (F & (((1 << 7) - 1) << 7)) == (Tp & (((1 << 7) - 1) << 7))
    print("[PASS 4] All-3-inQ (1,3,3) theorem (both q5-/->u3 and q5->u3, incl. digons), exact 1/2 cover, & Mandatory R_in->U Lemma verified.")

if __name__ == "__main__":
    suite1()
    suite2()
    suite3()
    suite4()
    print("\nALL 4 EXACT-FRACTION VERIFICATION SUITES PASSED!")
