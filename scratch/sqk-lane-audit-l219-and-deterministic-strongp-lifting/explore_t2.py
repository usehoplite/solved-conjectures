from itertools import combinations
import random

def is_qk(n, out, Q):
    Q = set(Q)
    for u in Q:
        for v in out[u]:
            if v in Q:
                return False
    cov1 = set(Q)
    for u in Q:
        cov1 |= out[u]
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= out[u]
    return len(cov2) == n

def all_qks(n, out):
    res = []
    for r in range(1, n + 1):
        for comb in combinations(range(n), r):
            if is_qk(n, out, comb):
                res.append(frozenset(comb))
    return res

def cov1(out, Q):
    c = set(Q)
    for u in Q:
        c |= out[u]
    return c

def strong_p_pairs(n, out):
    qks = all_qks(n, out)
    c1s = [cov1(out, q) for q in qks]
    pairs = []
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]) and len(c1s[i] | c1s[j]) == n:
                pairs.append((qks[i], qks[j]))
    return pairs

def build_blowup(sizes):
    groups = []
    idx = 0
    for s in sizes:
        groups.append(list(range(idx, idx + s)))
        idx += s
    n = idx
    out = [set() for _ in range(n)]
    for g in range(3):
        if len(groups[g]) == 3:
            a, b, c = groups[g]
            out[a].add(b); out[b].add(c); out[c].add(a)
        for u in groups[g]:
            for v in groups[(g + 1) % 3]:
                out[u].add(v)
    return n, out

n7, out7 = build_blowup([3, 3, 1])
sp7 = strong_p_pairs(n7, out7)
print(f"1. C3[C3,C3,1] (n={n7}): #QKs={len(all_qks(n7, out7))}, #StrongP={len(sp7)}")

n9, out9 = build_blowup([3, 3, 3])
sp9 = strong_p_pairs(n9, out9)
print(f"   C3[C3,C3,C3] (n={n9}): #QKs={len(all_qks(n9, out9))}, #StrongP={len(sp9)}")

random.seed(42)
for b_type, b_arcs in [("C3", [(0,1),(1,2),(2,0)]), ("C5", [(0,1),(1,2),(2,3),(3,4),(4,0)])]:
    nb = 3 if b_type == "C3" else 5
    fails_fixed = 0
    fails_global = 0
    first_fixed = None
    first_global = None
    for trial in range(1000):
        n = 3 + nb
        out = [set() for _ in range(n)]
        out[0].add(1); out[1].add(2); out[2].add(0)
        for u, v in b_arcs:
            out[3+u].add(3+v)
        for u in range(3):
            for v in range(3, n):
                if random.random() < 0.35:
                    out[u].add(v)
        qks = all_qks(n, out)
        ext1 = [q for q in qks if (q & {0,1,2}) == {0}]
        ext2 = [q for q in qks if (q & {0,1,2}) == {1}]
        ok_fixed = False
        for q1 in ext1:
            c1 = cov1(out, q1)
            for q2 in ext2:
                if q1.isdisjoint(q2) and len(c1 | cov1(out, q2)) == n:
                    ok_fixed = True
                    break
            if ok_fixed: break
        if not ok_fixed:
            fails_fixed += 1
            if first_fixed is None:
                first_fixed = [sorted(s) for s in out]
            sp = strong_p_pairs(n, out)
            if not sp:
                fails_global += 1
                if first_global is None:
                    first_global = [sorted(s) for s in out]
    print(f"2. SCC H=C3 -> B={b_type}: fixed-pair fails={fails_fixed}/1000, global Strong-P fails={fails_global}/1000")
    if first_fixed:
        print(f"   First fixed-pair fail: {first_fixed}")
    if first_global:
        print(f"   First GLOBAL Strong-P fail: {first_global}")

# Test SCC where H = C2 (0<->1) and B = C3 (2->3->4->2), EVERY arc pattern from {0,1} to {2,3,4} (64 patterns)
c2c3_fixed_fails = 0
for mask in range(64):
    out = [{1}, {0}, {3}, {4}, {2}]
    for i in range(2):
        for j in range(3):
            if (mask >> (3*i + j)) & 1:
                out[i].add(2 + j)
    qks = all_qks(5, out)
    ext1 = [q for q in qks if (q & {0,1}) == {0}]
    ext2 = [q for q in qks if (q & {0,1}) == {1}]
    ok = any(q1.isdisjoint(q2) and len(cov1(out, q1) | cov1(out, q2)) == 5 for q1 in ext1 for q2 in ext2)
    if not ok:
        c2c3_fixed_fails += 1
print(f"3. Exhaustive H=C2 -> B=C3 (64 arc patterns): fixed-pair fails={c2c3_fixed_fails}/64")

# Test SCC where H = C2 (0<->1) and B = random 5-vertex tournament or random 4-vertex Strong-P
random.seed(123)
scc_fails = 0
first_scc = None
for trial in range(500):
    # Random 4-vertex SF B that has Strong-P
    outB = [set() for _ in range(4)]
    for u in range(4):
        for v in range(4):
            if u != v and random.random() < 0.45:
                outB[u].add(v)
    if any(not any(v in outB[u] for u in range(4)) for v in range(4)):
        continue
    if not strong_p_pairs(4, outB):
        continue
    out = [{1}, {0}] + [{v + 2 for v in s} for s in outB]
    for u in range(2):
        for v in range(2, 6):
            if random.random() < 0.4:
                out[u].add(v)
    qks = all_qks(6, out)
    ext1 = [q for q in qks if (q & {0,1}) == {0}]
    ext2 = [q for q in qks if (q & {0,1}) == {1}]
    ok = any(q1.isdisjoint(q2) and len(cov1(out, q1) | cov1(out, q2)) == 6 for q1 in ext1 for q2 in ext2)
    if not ok:
        scc_fails += 1
        if first_scc is None:
            first_scc = [sorted(s) for s in out]
print(f"4. Random H=C2 -> 4v Strong-P B: fixed-pair fails={scc_fails}")
if first_scc:
    print(f"   First fail: {first_scc}")
    print(f"   Global Strong-P on fail: {len(strong_p_pairs(6, [set(s) for s in first_scc]))}")
