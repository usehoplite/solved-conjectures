import random
from fractions import Fraction
from probe_targets import get_qks, is_sc, solve_wlqk_lp, gen_oriented_sc_alpha2

def get_kings(n, adj, subset):
    """Return list of kings of D[subset]."""
    sub_mask = 0
    for v in subset:
        sub_mask |= (1 << v)
    kings = []
    for v in subset:
        c1 = (1 << v) | (adj[v] & sub_mask)
        c2 = c1
        m = c1
        while m:
            lb = m & -m
            x = lb.bit_length() - 1
            c2 |= (adj[x] & sub_mask)
            m ^= lb
        if c2 == sub_mask:
            kings.append(v)
    return kings

def test_restricted_family(n_B, n_A, n_M, count=150):
    """Test restricted QK family:
    F1 = all QKs intersecting {u*} u M^- (i.e. {u*, b} or {m, x} or {m1, m2} or {m})
    F2 = all QKs of form {u*, b} (b in B) OR {m, x} (m in M^-, x in B u M^-) OR {m}
    """
    rng = random.Random(1000 + n_B * 100 + n_A * 10 + n_M)
    min_all = Fraction(1)
    min_f1 = Fraction(1)
    min_f2 = Fraction(1)
    f1_fails = 0
    f2_fails = 0
    tested = 0
    for _ in range(count):
        res = gen_oriented_sc_alpha2(rng, n_B, n_A, n_M)
        if res is None:
            continue
        n, adj, B, A, M = res
        # Require D[B] has NO source (since u* in U forces D[B cap N+[J*]] has C3!)
        B_mask = sum(1 << b for b in B)
        if any(((1 << b) | (adj[b] & B_mask)) == B_mask for b in B):
            continue
        qks = get_qks(n, adj)
        t_all, _ = solve_wlqk_lp(n, qks)
        tested += 1
        if t_all < min_all:
            min_all = t_all
        uM_mask = 1 | sum(1 << m for m in M)
        BM_mask = B_mask | sum(1 << m for m in M)
        f1 = [(q, c) for (q, c) in qks if (q & uM_mask) != 0]
        f2 = [(q, c) for (q, c) in qks if ((q & uM_mask) != 0 and (q & ~(1 | BM_mask)) == 0)]
        t1, _ = solve_wlqk_lp(n, f1) if f1 else (Fraction(0), [])
        t2, _ = solve_wlqk_lp(n, f2) if f2 else (Fraction(0), [])
        if t1 < min_f1:
            min_f1 = t1
        if t2 < min_f2:
            min_f2 = t2
        if t1 < Fraction(1, 2):
            f1_fails += 1
        if t2 < Fraction(1, 2):
            f2_fails += 1
    print(f"({n_B},{n_A},{n_M}) [no-src B]: tested={tested}, min_all={min_all}, min_F1={min_f1} (fails={f1_fails}), min_F2={min_f2} (fails={f2_fails})")

for shape in [(3,2,1), (4,2,1), (5,2,1), (3,2,2), (3,3,2), (4,2,2), (5,2,2), (3,2,3), (4,2,3)]:
    test_restricted_family(*shape, count=150)
