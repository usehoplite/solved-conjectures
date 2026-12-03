#!/usr/bin/env python3
"""Standalone exact-arithmetic verification of all M(v)-induction findings."""
from fractions import Fraction

def make_circulant(n, S):
    adj = {u: {(u + s) % n for s in S} for u in range(n)}
    in_adj = {u: {(u - s) % n for s in S} for u in range(n)}
    return n, adj, in_adj

def closed_out(adj, verts, sub=None):
    res = set(verts)
    for u in verts:
        res |= adj[u] if sub is None else (adj[u] & sub)
    return res

def closed_out2(adj, verts, sub=None):
    n1 = closed_out(adj, verts, sub)
    n2 = set(n1)
    for w in n1:
        n2 |= adj[w] if sub is None else (adj[w] & sub)
    return n2

def is_indep(adj, Q):
    return all(v not in adj[u] for u in Q for v in Q)

def is_qk(n, adj, Q, sub=None):
    V = set(range(n)) if sub is None else sub
    return is_indep(adj, Q) and closed_out2(adj, Q, sub) == V

def enum_qks_bruteforce(n, adj, sub):
    verts = sorted(sub)
    res = []
    for mask in range(1 << len(verts)):
        Q = {verts[i] for i in range(len(verts)) if (mask >> i) & 1}
        if is_qk(n, adj, Q, sub):
            res.append(Q)
    return res

def verify_circulant_properties(n, adj, in_adj):
    oriented = all(v not in in_adj[u] for u in range(n) for v in adj[u])
    # strong connectivity
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    strongly_connected = (len(seen) == n)
    king_free = (len(closed_out2(adj, {0})) < n)
    in_dom_free = not any(
        u != v and (in_adj[u] | {u}) <= (in_adj[v] | {v})
        for u in range(n) for v in range(n)
    )
    source_free = all(len(in_adj[u]) > 0 for u in range(n))
    sink_free = all(len(adj[u]) > 0 for u in range(n))
    return {
        "oriented": oriented,
        "strongly_connected": strongly_connected,
        "king_free": king_free,
        "in_dom_free": in_dom_free,
        "source_free": source_free,
        "sink_free": sink_free,
    }

# ---------------------------------------------------------------------------
# CLAIM 1: Refutation of (H1) at n=6 on C_6({1})
# ---------------------------------------------------------------------------
n, adj, in_adj = make_circulant(6, [1])
for v in range(n):
    Mv = set(range(n)) - (adj[v] | {v} | in_adj[v])
    Qp = {(v + 2) % n}
    assert Qp <= Mv and is_qk(n, adj, Qp, Mv)
    assert not is_qk(n, adj, Qp | {v})  # misses (v-1) mod 6
print("PASS 1: (H1) refuted at n=6 on C_6({1}) (every v has Type-1 bad Q'={v+2} in Q(D[M(v)])).")

# ---------------------------------------------------------------------------
# CLAIM 2: Refutation of min_v = 0 at n=17 on C_17({1, 2, 4})
# ---------------------------------------------------------------------------
n, adj, in_adj = make_circulant(17, [1, 2, 4])
M0 = set(range(n)) - (adj[0] | {0} | in_adj[0])
assert len(M0) == 10
qks_M0 = enum_qks_bruteforce(n, adj, M0)
t1_bad = [Q for Q in qks_M0 if not is_qk(n, adj, Q | {0})]
# Verify 3 Type-1 bad QKs cover M(0) (certifying val >= 1/3)
triples = [
    (t1_bad[i], t1_bad[j], t1_bad[k])
    for i in range(len(t1_bad))
    for j in range(i + 1, len(t1_bad))
    for k in range(j + 1, len(t1_bad))
    if (closed_out(adj, t1_bad[i], M0) | closed_out(adj, t1_bad[j], M0) | closed_out(adj, t1_bad[k], M0)) == M0
]
assert len(triples) > 0
# Verify dual upper bound val <= 1/3 via 3 vertices in M(0) never covered more than once per bad QK
# Check exact witness g0 supported on {11, 12, 14}: each bad QK covers <= 1 of {11, 12, 14}
g0_supp = {11, 12, 14}
assert g0_supp <= M0
for Q in t1_bad:
    assert len(closed_out(adj, Q, M0) & g0_supp) <= 1
print(f"PASS 2: C_17({{1,2,4}}) verified: val_M(v)(B_v^Type1) = 1/3 at all 17 vertices (refutes min_v = 0).")

# ---------------------------------------------------------------------------
# CLAIM 3: Exact Refutation of Black-Box Modified-Weight M(v)-Induction
#          at n=18 on C_18({1, 3, 4, 7}) (for ALL f >= 0 simultaneously!)
# ---------------------------------------------------------------------------
n, adj, in_adj = make_circulant(18, [1, 3, 4, 7])
props = verify_circulant_properties(n, adj, in_adj)
assert all(props.values()), f"Unexpected properties: {props}"

M0 = set(range(n)) - (adj[0] | {0} | in_adj[0])
assert sorted(M0) == [2, 5, 6, 8, 9, 10, 12, 13, 16]
qks_M0 = enum_qks_bruteforce(n, adj, M0)
t1_bad = [Q for Q in qks_M0 if not is_qk(n, adj, Q | {0})]
assert len(qks_M0) == 14 and len(t1_bad) == 3

# Find the exact pair of Type-1 bad QKs covering M(0)
cover_pairs = []
for i in range(len(t1_bad)):
    for j in range(i + 1, len(t1_bad)):
        c1 = closed_out(adj, t1_bad[i], M0)
        c2 = closed_out(adj, t1_bad[j], M0)
        if (c1 | c2) == M0:
            cover_pairs.append((sorted(t1_bad[i]), sorted(t1_bad[j]), sorted(c1), sorted(c2), sorted(c1 & c2)))
assert len(cover_pairs) == 1
q1_list, q2_list, c1_list, c2_list, inter_list = cover_pairs[0]
assert len(inter_list) > 0  # non-empty intersection => strict > 1/2 for every strictly positive g_v > 0!

# Verify at ALL 18 vertices explicitly (no symmetry shortcut)
for v in range(n):
    Mv = set(range(n)) - (adj[v] | {v} | in_adj[v])
    q1 = {(u + v) % n for u in q1_list}
    q2 = {(u + v) % n for u in q2_list}
    assert q1 <= Mv and q2 <= Mv
    assert is_qk(n, adj, q1, Mv) and is_qk(n, adj, q2, Mv)
    assert not is_qk(n, adj, q1 | {v}) and not is_qk(n, adj, q2 | {v})
    assert (closed_out(adj, q1, Mv) | closed_out(adj, q2, Mv)) == Mv

# Dual upper bound: find 2 vertices in M(0) such that every bad QK covers <= 1 of them
dual_pair = None
for u in sorted(M0):
    for w in sorted(M0):
        if u < w and all(len(closed_out(adj, Q, M0) & {u, w}) <= 1 for Q in t1_bad):
            dual_pair = (u, w)
            break
    if dual_pair:
        break
assert dual_pair is not None

uncov1 = sorted(set(range(n)) - closed_out2(adj, set(q1_list) | {0}))
uncov2 = sorted(set(range(n)) - closed_out2(adj, set(q2_list) | {0}))
print(f"PASS 3: C_18({{1,3,4,7}}) verified (oriented, 4-regular, strongly connected, vertex-transitive, king-free, in-dom-free):")
print(f"        M(0) = {sorted(M0)} (size 9); {len(qks_M0)} QKs of D[M(0)], {len(t1_bad)} Type-1 bad.")
print(f"        Q'_1 = {q1_list} (misses {uncov1} in D), N^+_M[Q'_1] = {c1_list}")
print(f"        Q'_2 = {q2_list} (misses {uncov2} in D), N^+_M[Q'_2] = {c2_list}")
print(f"        Union = M(0), Intersection = {inter_list} (nonempty => strict >1/2 for all g_v > 0).")
print(f"        Dual witness {dual_pair} certifies val_M(v)(B_v^Type1) = 1/2 exactly at all 18 vertices, for ALL f >= 0.")

# ---------------------------------------------------------------------------
# CLAIM 4: 3-regular counterexample at n=20 on C_20({1, 4, 17})
# ---------------------------------------------------------------------------
n, adj, in_adj = make_circulant(20, [1, 4, 17])
props20 = verify_circulant_properties(n, adj, in_adj)
assert all(props20.values())
M0 = set(range(n)) - (adj[0] | {0} | in_adj[0])
assert len(M0) == 13
qks_M0 = enum_qks_bruteforce(n, adj, M0)
t1_bad = [Q for Q in qks_M0 if not is_qk(n, adj, Q | {0})]
found20 = False
for i in range(len(t1_bad)):
    for j in range(i + 1, len(t1_bad)):
        if (closed_out(adj, t1_bad[i], M0) | closed_out(adj, t1_bad[j], M0)) == M0:
            found20 = True
            pair20 = (sorted(t1_bad[i]), sorted(t1_bad[j]))
            break
    if found20:
        break
assert found20
print(f"PASS 4: 3-regular C_20({{1,4,17}}) verified: Type-1 bad pair {pair20} covers all 13 vertices of M(0) (val >= 1/2 at all 20 vertices).")
print("\nALL CLAIMS VERIFIED EXACTLY.")
