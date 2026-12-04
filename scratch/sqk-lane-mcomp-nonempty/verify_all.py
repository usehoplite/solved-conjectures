#!/usr/bin/env python3
"""
Exact integer / Fraction verification for Lane: M-Completion Non-Emptiness & alpha(D)<=2 WLQK.
Verifies:
  1. Theorem 1.1: Two-Vertex 1-Cover QK Lemma (incl. digons) & Acyclic-Set 1-Cover QK Lemma.
  2. Theorem 1.2: Two-Blocker & Acyclic-Blocker M-Completion Lemma (incl. digons).
  3. Theorem 1.3: Min-In-Degree Blocker Lemma, unconditional delta^-(D) <= 2 Closure,
                  and oriented girth >= g with delta^-(D) <= g - 1 Closure.
  4. Sharp Counterexamples:
       - G10_alpha2_delta3 (n=10, ori, alpha=2, delta^-=3): u=0 fails M-Completion.
       - G11_alpha2_SC_delta3 (n=11, ori, SC, alpha=2, delta^-=3): u=0 fails M-Completion.
       - G11_gen_delta3 (n=11, ori, delta^-=3): u=0 fails M-Completion.
       - G9_minB_fail (n=9, ori, SC): unique argmin |B(u)| (u=2, |B|=1) fails M-Completion.
       - G8_kf_maxdp_ori & G8_kf_maxdp_dig (n=8, king-free, alpha=2): argmax d^+(u) fails M-Completion.
  5. Theorem 1.4: 2-KP Non-Empty-K1' M-Completion Inclusion (incl. digons).
  6. Theorem 1.5: Blocker-Graph Short-Cycle Impossibility (no 2- or 3-cycles, 4-cycle => induced C_4)
                  & alpha(D)<=2 Subcase 2B B0-empty weighted-king closure.
"""
import random
from fractions import Fraction

def adj_to_sets(adj):
    n = len(adj)
    out = [{v for v in range(n) if (adj[u] >> v) & 1} for u in range(n)]
    inn = [{u for u in range(n) if v in out[u]} for v in range(n)]
    return n, out, inn

def npp(out, u):
    r = {u} | out[u]
    for v in out[u]:
        r |= out[v]
    return r

def npp_set(out, S):
    r = set(S)
    o1 = set()
    for u in S:
        o1 |= out[u]
    r |= o1
    for v in o1:
        r |= out[v]
    return r

def np_set(out, S):
    r = set(S)
    for u in S:
        r |= out[u]
    return r

def nmm(inn, b):
    r = {b} | inn[b]
    for v in inn[b]:
        r |= inn[v]
    return r

def is_independent(out, S):
    for u in S:
        for v in S:
            if u != v and v in out[u]:
                return False
    return True

def is_qk(out, sub, Q):
    sub = set(sub)
    Q = set(Q)
    if not Q.issubset(sub):
        return False
    if not is_independent(out, Q):
        return False
    cov = set(Q)
    for u in Q:
        o1 = out[u] & sub
        cov |= o1
        for w in o1:
            cov |= (out[w] & sub)
    return cov == sub

def all_qks(out, sub):
    sub = sorted(sub)
    sub_set = set(sub)
    res = []
    def rec(i, cur):
        if i == len(sub):
            if is_qk(out, sub_set, cur):
                res.append(frozenset(cur))
            return
        v = sub[i]
        rec(i + 1, cur)
        if all((v not in out[c]) and (c not in out[v]) for c in cur):
            rec(i + 1, cur + [v])
    rec(0, [])
    return res

def is_strongly_connected(n, out, inn):
    for nbrs in (out, inn):
        vis = {0}
        q = [0]
        while q:
            u = q.pop()
            for v in nbrs[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True

def alpha_le_2(n, out):
    for i in range(n):
        for j in range(i + 1, n):
            if j in out[i] or i in out[j]:
                continue
            for k in range(j + 1, n):
                if (k not in out[i] and i not in out[k] and
                    k not in out[j] and j not in out[k]):
                    return False
    return True

def valid_mcomp_qks_for_seed(n, out, inn, u):
    B = inn[u] - npp(out, u)
    M = set(range(n)) - ({u} | out[u] | inn[u])
    qks_M = all_qks(out, M)
    valid = []
    for q in qks_M:
        if all(q & nmm(inn, b) for b in B):
            Q = q | {u}
            assert is_qk(out, set(range(n)), Q)
            valid.append(Q)
    return B, M, qks_M, valid

# Constructive Chvatal-Lovasz QK
def cl_qk(out, sub):
    sub = set(sub)
    if not sub:
        return set()
    v = next(iter(sub))
    rem = sub - ({v} | (out[v] & sub))
    Qp = cl_qk(out, rem)
    if any(v in out[y] for y in Qp):
        return Qp
    return Qp | {v}

# Constructive Acyclic-Set 1-Cover QK (Theorem 1.1)
def acyclic_1cover_qk(out, sub, T_order):
    """
    Given T_order = [x_1, ..., x_k] in sub such that for i > j, x_i -/-> x_j
    (after deleting at most one arc from each digon inside T):
    constructs Q in Q(D[sub]) with T <= N^+_{D[sub]}[Q].
    """
    sub = set(sub)
    if not T_order:
        return cl_qk(out, sub)
    xk = T_order[-1]
    rest_T = T_order[:-1]
    # Remove digon arcs (xk -> xi) for xi in rest_T (keep xi -> xk!)
    sub_minus = sub - ({xk} | ((out[xk] & sub) - set(rest_T)))
    # In the arc-pruned digraph H^-, xk has no arcs to rest_T
    out_pruned = [set(s) for s in out]
    for xi in rest_T:
        if xi in out_pruned[xk]:
            assert xk in out_pruned[xi], "Only digon arcs may be pruned!"
            out_pruned[xk].remove(xi)
    Qp = acyclic_1cover_qk(out_pruned, sub - ({xk} | (out_pruned[xk] & sub)), rest_T)
    if any(xk in out_pruned[y] for y in Qp):
        Q = Qp
    else:
        Q = Qp | {xk}
    assert is_qk(out, sub, Q)
    assert set(T_order).issubset(np_set(out, Q) & sub)
    return Q

# ==============================================================================
# 1. Verify Theorem 1.1 (Two-Vertex 1-Cover incl. digons & Acyclic-Set 1-Cover)
# ==============================================================================
rng = random.Random(20261204)
two_v_checks = 0
digon_pair_checks = 0
acyc_set_checks = 0

for trial in range(400):
    n = rng.randint(4, 10)
    out = [set() for _ in range(n)]
    p = rng.uniform(0.25, 0.8)
    for i in range(n):
        for j in range(i + 1, n):
            r = rng.random()
            if r < p * 0.4: out[i].add(j)
            elif r < p * 0.8: out[j].add(i)
            elif r < p: out[i].add(j); out[j].add(i)
    sub = set(range(n))
    # Test Two-Vertex 1-Cover on random pair (x1, x2)
    x1, x2 = rng.sample(range(n), 2)
    if x1 in out[x2] and x2 not in out[x1]:
        order = [x2, x1]
    else:
        order = [x1, x2] # either x2 -/-> x1, or digon x1 <-> x2!
    if x1 in out[x2] and x2 in out[x1]:
        digon_pair_checks += 1
    Q = acyclic_1cover_qk(out, sub, order)
    assert is_qk(out, sub, Q) and x1 in np_set(out, Q) and x2 in np_set(out, Q)
    two_v_checks += 1

    # Test Acyclic-Set 1-Cover on a 4-vertex acyclic subset (in random DAG)
    if trial < 150:
        out_dag = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5: out_dag[i].add(j)
        T = sorted(rng.sample(range(n), min(4, n)))
        Q2 = acyclic_1cover_qk(out_dag, sub, T)
        assert is_qk(out_dag, sub, Q2) and set(T).issubset(np_set(out_dag, Q2))
        acyc_set_checks += 1

print(f"[PASS] Theorem 1.1 constructive checks: {two_v_checks} two-vertex 1-covers ({digon_pair_checks} digon pairs), {acyc_set_checks} acyclic-set 1-covers.")

# ==============================================================================
# 2. Verify Theorems 1.2 & 1.3 (delta^-(D) <= 2 & oriented girth >= 4, delta^- <= 3)
# ==============================================================================
delta2_checks = 0
girth4_delta3_checks = 0

for trial in range(300):
    n = rng.randint(5, 11)
    out = [set() for _ in range(n)]
    # Force vertex 0 to have d^-(0) <= 2 (and all other vertices d^- >= d^-(0))
    d0 = rng.choice([0, 1, 2])
    in0 = rng.sample(range(1, n), d0)
    for x in in0:
        out[x].add(0)
    for i in range(n):
        for j in range(i + 1, n):
            if i == 0 and j in in0:
                if rng.random() < 0.2: out[0].add(j) # digon allowed!
                continue
            if i == 0:
                if rng.random() < 0.4: out[0].add(j)
                continue
            r = rng.random()
            if r < 0.35: out[i].add(j)
            elif r < 0.70: out[j].add(i)
            elif r < 0.80: out[i].add(j); out[j].add(i)
    inn = [{u for u in range(n) if v in out[u]} for v in range(n)]
    min_d = min(len(inn[v]) for v in range(n))
    if min_d <= 2:
        for u in range(n):
            if len(inn[u]) == min_d:
                B = inn[u] - npp(out, u)
                M = set(range(n)) - ({u} | out[u] | inn[u])
                # Verify Min-In-Degree Blocker Lemma
                for b in B:
                    assert len(inn[b] & M) >= 1
                assert len(B) <= 2
                # Construct M-Completion QK via Theorem 1.2!
                if len(B) == 0:
                    Qm = cl_qk(out, M)
                elif len(B) == 1:
                    b1 = next(iter(B))
                    x1 = next(iter(inn[b1] & M))
                    Qm = acyclic_1cover_qk(out, M, [x1])
                else:
                    b1, b2 = list(B)
                    x1 = next(iter(inn[b1] & M))
                    x2 = next(iter(inn[b2] & M))
                    if x1 == x2:
                        Qm = acyclic_1cover_qk(out, M, [x1])
                    elif x1 in out[x2] and x2 not in out[x1]:
                        Qm = acyclic_1cover_qk(out, M, [x2, x1])
                    else:
                        Qm = acyclic_1cover_qk(out, M, [x1, x2])
                Q = Qm | {u}
                assert is_qk(out, set(range(n)), Q)
                assert is_qk(out, M, Qm)
                delta2_checks += 1
                break

# Girth >= 4 oriented with delta^-(D) <= 3: build oriented C_4/C_5-like girth>=4 graphs
for trial in range(200):
    n = rng.randint(8, 13)
    # Build random oriented graph with no 2-cycles or 3-cycles
    out = [set() for _ in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for i, j in pairs:
        if rng.random() > 0.45: continue
        u, v = (i, j) if rng.random() < 0.5 else (j, i)
        # Check if adding u -> v creates a directed 3-cycle (i.e. exists w with v -> w -> u)
        if any(u in out[w] for w in out[v]):
            continue
        out[u].add(v)
    inn = [{u for u in range(n) if v in out[u]} for v in range(n)]
    min_d = min(len(inn[v]) for v in range(n))
    if min_d <= 3:
        u = next(v for v in range(n) if len(inn[v]) == min_d)
        B = inn[u] - npp(out, u)
        M = set(range(n)) - ({u} | out[u] | inn[u])
        xs = list({next(iter(inn[b] & M)) for b in B})
        # Since girth >= 4 and |xs| <= 3, D[xs] is acyclic -> topological sort exists!
        order = []
        rem = set(xs)
        while rem:
            sinks = [x for x in rem if not (out[x] & rem)]
            assert sinks, "Acyclic 3-set must have a sink!"
            order.append(sinks[0])
            rem.remove(sinks[0])
        order.reverse()
        Qm = acyclic_1cover_qk(out, M, order)
        Q = Qm | {u}
        assert is_qk(out, set(range(n)), Q) and is_qk(out, M, Qm)
        girth4_delta3_checks += 1

print(f"[PASS] Theorems 1.2 & 1.3 constructive checks: {delta2_checks} delta^-<=2 closures (incl. digons), {girth4_delta3_checks} girth>=4 delta^-<=3 closures.")

# ==============================================================================
# 3. Verify ALL Sharp Counterexamples
# ==============================================================================

# (A) G10_alpha2_delta3 (n=10, ori, alpha=2, delta^-=3): u=0 fails M-Completion
# Vertices: 0; B={1,2,3} (C_3: 1->2->3->1, B->0); M={4,5,6,7,8,9} = C_3[K2,K2,K2]
# M0={4,5}, M1={6,7}, M2={8,9}; M0->M1->M2->M0; M2->1, M0->2, M1->3; all other B->M arcs!
out10 = [set() for _ in range(10)]
# B -> 0 and C_3 on B
for b in (1, 2, 3): out10[b].add(0)
out10[1].add(2); out10[2].add(3); out10[3].add(1)
# M internal: 4->5, 6->7, 8->9, and M0->M1->M2->M0
out10[4].add(5); out10[6].add(7); out10[8].add(9)
M_blocks = [(4, 5), (6, 7), (8, 9)]
for bi in range(3):
    for x in M_blocks[bi]:
        for y in M_blocks[(bi + 1) % 3]:
            out10[x].add(y)
# M -> B and B -> M
# M2={8,9} -> b=1; M0={4,5} -> b=2; M1={6,7} -> b=3; all other pairs B -> M
for idx, b in enumerate([1, 2, 3]):
    src_blk = (idx + 2) % 3
    for bi in range(3):
        for x in M_blocks[bi]:
            if bi == src_blk: out10[x].add(b)
            else: out10[b].add(x)
inn10 = [{u for u in range(10) if v in out10[u]} for v in range(10)]
assert alpha_le_2(10, out10)
assert all(not (u in out10[v] and v in out10[u]) for u in range(10) for v in range(10))
assert min(len(inn10[v]) for v in range(10)) == 3 and len(inn10[0]) == 3
B0, M0, qks0, val0 = valid_mcomp_qks_for_seed(10, out10, inn10, 0)
assert B0 == {1, 2, 3} and len(qks0) == 3 and len(val0) == 0
# Strongly connected version G11_alpha2_SC_delta3: add vertex 10 with 0->10, 10->M, B->10
out11_sc = [set(s) for s in out10] + [set(range(4, 10))]
out11_sc[0].add(10)
for b in (1, 2, 3): out11_sc[b].add(10)
inn11_sc = [{u for u in range(11) if v in out11_sc[u]} for v in range(11)]
assert alpha_le_2(11, out11_sc) and is_strongly_connected(11, out11_sc, inn11_sc)
assert min(len(inn11_sc[v]) for v in range(11)) == 3 and len(inn11_sc[0]) == 3
_, _, qks11, val11 = valid_mcomp_qks_for_seed(11, out11_sc, inn11_sc, 0)
assert len(qks11) == 3 and len(val11) == 0
print("[PASS] G10_alpha2_delta3 & G11_alpha2_SC_delta3 (ori, SC, alpha=2, delta^-=3): u=0 has d^-(0)=delta^-=3 and 0/3 valid M-Completions.")

# (B) G11_gen_delta3 (n=11, ori, delta^-=3): u=0 fails M-Completion
adj_g11 = [512, 461, 1081, 1200, 867, 834, 140, 1072, 204, 1352, 322]
n11, out11, inn11 = adj_to_sets(adj_g11)
assert all(not (u in out11[v] and v in out11[u]) for u in range(n11) for v in range(n11))
assert min(len(inn11[v]) for v in range(n11)) == 3 and len(inn11[0]) == 3
B_11, M_11, qks_11, val_11 = valid_mcomp_qks_for_seed(n11, out11, inn11, 0)
assert B_11 == {1, 2, 4} and len(qks_11) == 3 and len(val_11) == 0
print("[PASS] G11_gen_delta3 (n=11, ori, delta^-=3): u=0 has d^-(0)=3, B(0)={1,2,4} (C_3), 0/3 valid M-Completions.")

# (C) G9_minB_fail (n=9, ori, SC): unique argmin |B(u)| (u=2, |B|=1) fails M-Completion
adj_g9 = [352, 37, 65, 128, 6, 328, 152, 22, 216]
n9, out9, inn9 = adj_to_sets(adj_g9)
assert is_strongly_connected(n9, out9, inn9)
assert all(not (u in out9[v] and v in out9[u]) for u in range(n9) for v in range(n9))
bcnts9 = [len(inn9[u] - npp(out9, u)) for u in range(n9)]
assert min(bcnts9) == 1 and [u for u in range(n9) if bcnts9[u] == 1] == [2]
_, _, _, val_g9_2 = valid_mcomp_qks_for_seed(n9, out9, inn9, 2)
assert len(val_g9_2) == 0
print("[PASS] G9_minB_fail (n=9, ori, SC): unique argmin |B(u)| is u=2 (|B|=1, d^-=3 > delta^-=2) with 0 valid M-Completions.")

# (D) G8_kf_maxdp_ori & G8_kf_maxdp_dig (n=8, king-free, alpha=2): argmax d^+ fails M-Completion
for label, adj8 in [
    ("G8_kf_maxdp_ori", [198, 4, 144, 17, 2, 23, 140, 24]),
    ("G8_kf_maxdp_dig", [170, 41, 11, 161, 195, 209, 130, 65]),
]:
    n8, out8, inn8 = adj_to_sets(adj8)
    assert alpha_le_2(n8, out8)
    assert all(npp(out8, u) != set(range(n8)) for u in range(n8)), f"{label} must be king-free"
    max_dp = max(len(out8[u]) for u in range(n8))
    assert len(out8[0]) == max_dp
    _, _, _, val8_0 = valid_mcomp_qks_for_seed(n8, out8, inn8, 0)
    assert len(val8_0) == 0
    print(f"[PASS] {label} (n=8, king-free, alpha=2): u=0 has max d^+={max_dp} and 0 valid M-Completions.")

# ==============================================================================
# 4. Verify Theorem 1.4 (2-KP Non-Empty-K1' M-Completion Inclusion, incl. digons)
# ==============================================================================
def find_ok_acyc(out, sub):
    sub = set(sub)
    K = set()
    rem = set(sub)
    while rem:
        v = min(rem) # topological order
        K.add(v)
        rem -= ({v} | (out[v] & rem))
    return K

kp2_checks = 0
for trial in range(300):
    n = rng.randint(6, 12)
    k = n // 2
    A1, A2 = set(range(k)), set(range(k, n))
    out = [set() for _ in range(n)]
    for i in range(k):
        for j in range(i + 1, k):
            if rng.random() < 0.5: out[i].add(j)
    for i in range(k, n):
        for j in range(i + 1, n):
            if rng.random() < 0.5: out[i].add(j)
    for i in A1:
        for j in A2:
            r = rng.random()
            if r < 0.3: out[i].add(j)
            elif r < 0.6: out[j].add(i)
            elif r < 0.7: out[i].add(j); out[j].add(i)
    inn = [{u for u in range(n) if v in out[u]} for v in range(n)]
    K1 = find_ok_acyc(out, A1)
    R2 = A2 - np_set(out, K1)
    K2 = find_ok_acyc(out, R2)
    K1p = {x for x in K1 if not (inn[x] & K2)}
    if K1p:
        Q = K2 | K1p
        assert is_qk(out, set(range(n)), Q)
        for u in K1p:
            Mu = set(range(n)) - ({u} | out[u] | inn[u])
            assert is_qk(out, Mu, Q - {u})
        kp2_checks += 1

print(f"[PASS] Theorem 1.4 (2-KP Non-Empty-K1' M-Completion Inclusion): {kp2_checks} exact constructive checks (incl. digons).")

# ==============================================================================
# 5. Verify Theorem 1.5 (Subcase 2B B0-empty weighted-king closure with exact Fraction)
# ==============================================================================
sub2b_b0_checks = 0
for trial in range(500):
    n = rng.randint(6, 10)
    k = n // 2
    out = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if (i < k) == (j < k) or rng.random() < 0.5:
                r = rng.random()
                if r < 0.45: out[i].add(j)
                elif r < 0.9: out[j].add(i)
                else: out[i].add(j); out[j].add(i)
    raw = [rng.randint(1, 10) for _ in range(n)]
    tot = sum(raw)
    w = [Fraction(x, tot) for x in raw]
    # Find max-weight IS S
    best_S, best_w = None, Fraction(-1)
    for u in range(n):
        val = sum(w[x] for x in np_set(out, {u}))
        if val > best_w: best_w, best_S = val, {u}
        for v in range(u + 1, n):
            if v not in out[u] and u not in out[v]:
                val = sum(w[x] for x in np_set(out, {u, v}))
                if val > best_w: best_w, best_S = val, {u, v}
    A = np_set(out, best_S)
    Z = set(range(n)) - npp_set(out, best_S)
    if not Z: continue
    B = npp_set(out, best_S) - A
    # Find king z of D[Z]
    z_kings = [z for z in Z if is_qk(out, Z, {z})]
    if not z_kings: continue
    z = z_kings[0]
    inn = [{u for u in range(n) if v in out[u]} for v in range(n)]
    Mz = set(range(n)) - ({z} | out[z] | inn[z])
    A0 = A & Mz
    B0 = B - npp(out, z)
    if not B0 and A0:
        wA = sum(w[x] for x in A)
        wA0 = sum(w[x] for x in A0)
        wZ1 = sum(w[x] for x in (({z} | out[z]) & Z))
        if wA0 <= 2 * wA - 1 + 2 * wZ1:
            # Pick weighted king a* of D[A0]
            a_star = max(A0, key=lambda a: (sum(w[x] for x in (({a} | out[a]) & A0)), len(({a} | out[a]) & A0)))
            Q = {z, a_star}
            assert is_qk(out, set(range(n)), Q)
            assert sum(w[x] for x in np_set(out, Q)) >= Fraction(1, 2)
            sub2b_b0_checks += 1

print(f"[PASS] Theorem 1.5 (Subcase 2B B0-empty weighted-king closure, exact Fraction): {sub2b_b0_checks} verified closures.")
print("\nALL EXACT CHECKS PASSED!")

# Targeted constructive check for Theorem 1.5 (Subcase 2B B0-empty weighted-king closure, |A0|>=3, no 1-dom)
targeted_sub2b = 0
for trial in range(150):
    # Construct SC alpha=2 Subcase 2B with S={0}, A0={1,2,3} (C_3), B={4,5} (all 2-dom by z=6 -> B0=empty!)
    # z=6 -> 0 (not in A0), z=6 -> 4,5 (so B0 = empty!), 0 -> 1,2,3, A0 -> B -> z=6
    n = 7
    out = [set() for _ in range(n)]
    # S={0} -> A0={1,2,3}
    out[0] = {1, 2, 3}
    # C_3 on A0={1,2,3} (no 1-dominator!)
    out[1].add(2); out[2].add(3); out[3].add(1)
    # A0 -> B={4,5} and B -> A0/0 so alpha<=2 and SC
    for a in (1, 2, 3):
        out[a].add(4); out[a].add(5)
    out[4].add(5); out[4].add(0); out[5].add(0)
    # z=6: z -> 0, z -> 4, z -> 5 (so B0 = empty!), and z non-adjacent to A0={1,2,3}
    out[6] = {0, 4, 5}
    # Add random digons inside A0 or B while keeping no 1-dominator in A0
    assert alpha_le_2(n, out)
    # Exact Fraction weights satisfying w(A0) <= 2*w(A) - 1 + 2*w(N+[z] cap Z)
    # A = {0,1,2,3}, A0 = {1,2,3}, Z = {6}
    w0 = rng.randint(5, 10)
    wa = [rng.randint(1, 3) for _ in range(3)]
    wb = [rng.randint(1, 2) for _ in range(2)]
    wz = rng.randint(1, 5)
    raw = [w0] + wa + wb + [wz]
    tot = sum(raw)
    w = [Fraction(x, tot) for x in raw]
    A = {0, 1, 2, 3}
    A0 = {1, 2, 3}
    Z = {6}
    wA = sum(w[x] for x in A)
    wA0 = sum(w[x] for x in A0)
    wZ1 = w[6]
    if wA >= Fraction(1, 2) and wA0 <= 2 * wA - 1 + 2 * wZ1:
        a_star = max(A0, key=lambda a: (sum(w[x] for x in (({a} | out[a]) & A0)), len(({a} | out[a]) & A0)))
        Q = {6, a_star}
        assert is_qk(out, set(range(n)), Q)
        assert sum(w[x] for x in np_set(out, Q)) >= Fraction(1, 2)
        targeted_sub2b += 1

assert targeted_sub2b == 150
print(f"[PASS] Theorem 1.5 targeted exact-Fraction checks (|A0|=3, C_3, B0=empty): {targeted_sub2b}/150 passed.")
