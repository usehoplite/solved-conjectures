from fractions import Fraction
from itertools import combinations

# 1. Verify H10 (5-colorable Pair-Split counterexample!)
n = 10
colors = [i % 5 for i in range(n)]
arcs = [(0,4),(0,6),(0,8),(1,0),(1,8),(1,9),(2,0),(2,1),(2,4),(2,5),
        (3,0),(3,1),(3,2),(3,5),(3,6),(3,7),(4,1),(4,3),(4,6),(4,8),
        (5,1),(5,4),(5,7),(5,9),(6,2),(6,5),(6,9),(7,0),(7,1),(7,4),
        (7,6),(7,8),(8,2),(8,5),(8,6),(8,9),(9,0),(9,2),(9,3),(9,7)]

out = [set() for _ in range(n)]
inn = [set() for _ in range(n)]
for u, v in arcs:
    assert u != v and colors[u] != colors[v]
    assert (v, u) not in arcs
    out[u].add(v)
    inn[v].add(u)
assert len(arcs) == 40
sf = all(len(inn[v]) > 0 for v in range(n))
print(f"H10: n={n}, |A|={len(arcs)}, oriented complete 5-partite K_{{2,2,2,2,2}}, source_free={sf}")
print("in-degrees:", [len(inn[v]) for v in range(n)])
print("out-degrees:", [len(out[v]) for v in range(n)])

qks = []
for mask in range(1, 1 << n):
    S = [v for v in range(n) if (mask >> v) & 1]
    indep = True
    for i in range(len(S)):
        for j in range(i+1, len(S)):
            if S[j] in out[S[i]] or S[i] in out[S[j]]:
                indep = False
                break
        if not indep: break
    if not indep: continue
    d1 = set(S)
    for v in S: d1 |= out[v]
    d2 = set(d1)
    for v in d1: d2 |= out[v]
    if len(d2) == n:
        qks.append((S, d1))

print(f"|Q(H10)| = {len(qks)}")
for idx, (S, d1) in enumerate(qks):
    print(f"  QK {idx}: S={S}, N+[S]={sorted(d1)} (size {len(d1)}), missed={sorted(set(range(n))-d1)}")

max_union = 0
for i in range(len(qks)):
    for j in range(i, len(qks)):
        u = len(qks[i][1] | qks[j][1])
        if u > max_union: max_union = u
print(f"Max |N+[S1] U N+[S2]| = {max_union}/{n}  --> PAIR-SPLIT REFUTED!")

max_union3 = 0
for i, j, k in combinations(range(len(qks)), 3):
    u = len(qks[i][1] | qks[j][1] | qks[k][1])
    if u > max_union3: max_union3 = u
print(f"Max 3-QK union = {max_union3}/{n}")

counts = [sum(1 for _, d1 in qks if v in d1) for v in range(n)]
print("Coverage counts across 8 QKs:", counts, "min:", min(counts), f"({Fraction(min(counts), len(qks))})")

best_t = Fraction(0)
best_sub = None
for r in range(1, len(qks)+1):
    for comb in combinations(range(len(qks)), r):
        c = min(sum(1 for i in comb if v in qks[i][1]) for v in range(n))
        t = Fraction(c, r)
        if t > best_t:
            best_t = t
            best_sub = comb
print(f"Best uniform subset of QKs: t = {best_t} using QKs {best_sub}")

# 2. Check Paley_7: which pairs of 4-subsets + 21 transitive triples give exact 1/2 cover?
def is_qr(d): return (d % 7) in (1, 2, 4)
trans3 = []
for T in combinations(range(7), 3):
    a, b, c = T
    cyc = (is_qr(b-a) and is_qr(c-b) and is_qr(a-c)) or (is_qr(a-b) and is_qr(b-c) and is_qr(c-a))
    if not cyc:
        trans3.append(set(T))
print(f"\nPaley_7: {len(trans3)} transitive triples out of 35")

all4 = [set(A) for A in combinations(range(7), 4)]
trans3_set = {frozenset(T) for T in trans3}
ok_pairs = 0
fail_pairs = []
for i in range(len(all4)):
    for j in range(i+1, len(all4)):
        A1, A2 = all4[i], all4[j]
        need = [2 - (v in A1) - (v in A2) for v in range(7)]
        must = [v for v in range(7) if need[v] == 2]
        once = [v for v in range(7) if need[v] == 1]
        k = 3 - len(must)
        found = False
        for c1 in combinations(once, k):
            T1 = frozenset(must + list(c1))
            T2 = frozenset(must + [v for v in once if v not in c1])
            if T1 in trans3_set and T2 in trans3_set:
                found = True
                break
        if found:
            ok_pairs += 1
        else:
            fail_pairs.append((sorted(A1), sorted(A2)))
print(f"Paley_7: {ok_pairs}/{len(all4)*(len(all4)-1)//2} pairs of distinct 4-subsets complete with 2 trans-3 to exact 1/2 cover! Failures: {len(fail_pairs)}")
if fail_pairs:
    print("  Sample failures:", fail_pairs[:10])

ok5 = 0
for A in combinations(range(7), 5):
    A = set(A)
    need = [2 - (v in A) for v in range(7)]
    found = False
    for T1 in trans3:
        n1 = [need[v] - (v in T1) for v in range(7)]
        if min(n1) < 0: continue
        must = [v for v in range(7) if n1[v] == 2]
        once = [v for v in range(7) if n1[v] == 1]
        if len(must) > 3: continue
        for c2 in combinations(once, 3 - len(must)):
            T2 = frozenset(must + list(c2))
            T3 = frozenset(must + [v for v in once if v not in c2])
            if T2 in trans3_set and T3 in trans3_set:
                found = True
                break
        if found: break
    if found: ok5 += 1
print(f"Paley_7: {ok5}/21 single 5-subsets complete with 3 trans-3 to exact 1/2 cover!")
