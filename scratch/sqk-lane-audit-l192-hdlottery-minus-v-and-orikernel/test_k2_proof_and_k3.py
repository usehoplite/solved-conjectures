import random
from fractions import Fraction

def chvatal_lovasz_qk(verts, out, inn):
    """Construct a QK of D[verts] via Chvatal-Lovasz recursion."""
    if not verts:
        return set()
    v = next(iter(verts))
    rem = verts - ({v} | (out[v] & verts))
    Q = chvatal_lovasz_qk(rem, out, inn)
    if Q & inn[v]:
        return Q
    return Q | {v}

def is_qk(n, out, Q):
    for u in Q:
        if out[u] & Q:
            return False
    cov = set(Q)
    for u in Q:
        cov |= out[u]
        for w in out[u]:
            cov |= out[w]
    return len(cov) == n

def arc_cover_qk(n, out, inn, a1, a2):
    """Arc-Cover Chvatal-Lovasz Lemma: given arc a1 -> a2, returns QK disjoint from (N+(a1) u N+(a2)) \\ {a1, a2}."""
    assert a2 in out[a1]
    M = {a1} | out[a1] | out[a2]
    rem = set(range(n)) - M
    Qp = chvatal_lovasz_qk(rem, out, inn)
    if not (Qp & inn[a1]):
        Q = Qp | {a1}
    elif Qp & inn[a2]:
        Q = Qp
    else:
        Q = Qp | {a2}
    assert is_qk(n, out, Q)
    assert not (Q & ((out[a1] | out[a2]) - {a1, a2}))
    return Q

def construct_disjoint_qk_k2(n, out, inn, k1, k2):
    """Constructive proof of Universal |K|=2 Disjoint QK Theorem (digons allowed!)."""
    A1 = inn[k1]
    A2 = inn[k2]
    assert A1 and A2
    # Case 0: A1 cap A2 != empty
    common = A1 & A2
    if common:
        a = next(iter(common))
        rem = set(range(n)) - ({a} | out[a])
        Qp = chvatal_lovasz_qk(rem, out, inn)
        Q2 = Qp if (Qp & inn[a]) else (Qp | {a})
        assert is_qk(n, out, Q2) and k1 not in Q2 and k2 not in Q2
        return Q2, "Case0"
    # Case 1: non-adjacent pair (a1, a2) in A1 x A2
    for a1 in A1:
        for a2 in A2:
            if a2 not in out[a1] and a1 not in out[a2]:
                Q2 = {a1, a2}
                assert is_qk(n, out, Q2) and k1 not in Q2 and k2 not in Q2
                return Q2, "Case1"
    # Case 2: complete bipartite between A1 and A2
    a1 = next(iter(A1))
    a2 = next(iter(A2))
    if a2 in out[a1]:
        Q2 = arc_cover_qk(n, out, inn, a1, a2)
    else:
        assert a1 in out[a2]
        Q2 = arc_cover_qk(n, out, inn, a2, a1)
    assert is_qk(n, out, Q2) and k1 not in Q2 and k2 not in Q2
    return Q2, "Case2"

# Test on 5000 random source-free |K|=2 digraphs (both oriented and with digons!)
random.seed(2026)
counts = {"Case0": 0, "Case1": 0, "Case2": 0}
ori_hdl_ok = 0
for it in range(5000):
    n = 4 + (it % 9)
    allow_digons = (it % 2 == 1)
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add_e(u, v): out[u].add(v); inn[v].add(u)
    for v in range(2, n):
        c = random.randrange(3)
        if c == 0: add_e(0, v)
        elif c == 1: add_e(1, v)
        else: add_e(0, v); add_e(1, v)
    ok = True
    for u in range(2):
        cands = [v for v in range(2, n) if allow_digons or v not in out[u]]
        if not cands: ok = False; break
        add_e(random.choice(cands), u)
    if not ok: continue
    for u in range(2):
        for v in range(2, n):
            if random.random() < 0.25:
                if allow_digons or u not in out[v]:
                    add_e(u, v)
            if random.random() < 0.25:
                if allow_digons or v not in out[u]:
                    add_e(v, u)
    for u in range(2, n):
        for v in range(u + 1, n):
            if allow_digons:
                if random.random() < 0.3: add_e(u, v)
                if random.random() < 0.3: add_e(v, u)
            else:
                if random.random() < 0.5:
                    if random.randrange(2): add_e(u, v)
                    else: add_e(v, u)
    if any(len(inn[u]) == 0 for u in range(n)): continue
    Q2, case = construct_disjoint_qk_k2(n, out, inn, 0, 1)
    counts[case] += 1
    # If oriented, also verify our constructive HDLottery_{-v} for v in {0, 1}!
    if not allow_digons:
        for k_me, k_other in [(0, 1), (1, 0)]:
            # Find w with k_me -> w -> k_other (guaranteed by Lemma 3.1!)
            ws = [w for w in out[k_me] if k_other in out[w]]
            assert ws, "Lemma 3.1 violated!"
            w = ws[0]
            Qstar = arc_cover_qk(n, out, inn, k_me, w)
            # Check that 1/2 delta_K + 1/2 delta_Qstar witnesses HDLottery_{-k_me}(D)!
            assert k_other not in Qstar
            assert (k_me in Qstar) or (Qstar & inn[k_me])
        ori_hdl_ok += 1

print("Constructive |K|=2 Disjoint QK verified:", counts, "ori_hdl_ok =", ori_hdl_ok)
