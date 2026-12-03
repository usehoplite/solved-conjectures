from fractions import Fraction

n = 7
arcs = [
    (0,1),(0,2),(0,3),(0,4),(0,6),
    (1,4),(1,6),
    (2,1),(2,5),(2,6),
    (3,2),(3,4),
    (4,2),(4,3),(4,6),
    (5,0),(5,3),(5,6),
]
out = [set() for _ in range(n)]
adj = [set() for _ in range(n)]
for u, v in arcs:
    out[u].add(v)
    adj[u].add(v)
    adj[v].add(u)

def closed_out(S):
    r = set(S)
    for u in S:
        r |= out[u]
    return r

def two_out(S):
    return closed_out(closed_out(S))

def is_indep(S):
    return all(v not in adj[u] for u in S for v in S)

indep = []
for m in range(1, 1 << n):
    S = frozenset(u for u in range(n) if (m >> u) & 1)
    if is_indep(S):
        indep.append(S)

mis = [S for S in indep if all(not (S < T) for T in indep)]
qks = [S for S in indep if len(two_out(S)) == n]

p = {
    frozenset({1, 3}): Fraction(1, 6),
    frozenset({1, 5}): Fraction(1, 3),
    frozenset({2}): Fraction(1, 3),
    frozenset({4, 5}): Fraction(1, 6),
}

print(f"|I*|={len(indep)}, |MIS|={len(mis)}, |Q|={len(qks)}")
print("Non-QKs in MIS:", [sorted(S) for S in mis if S not in qks])
print("\nChecking p against all J in I*(D) under subset_cov:")
neg_I = []
neg_MIS = []
for J in indep:
    pay = Fraction(0)
    for I, w in p.items():
        g = (1 if J <= closed_out(I) else 0) - (1 if I <= closed_out(J) else 0)
        pay += w * g
    if pay < 0:
        neg_I.append((sorted(J), pay))
        if J in mis:
            neg_MIS.append((sorted(J), pay))
    if pay <= 0:
        print(f"  J={sorted(J)} (MIS={J in mis}, QK={J in qks}): payoff(p, J) = {pay}")

print("Negative in I*:", neg_I)
print("Negative in MIS:", neg_MIS)
for v in range(n):
    cov = sum(w for I, w in p.items() if v in closed_out(I))
    print(f"  v={v}: Pr[v in N+[I]] = {cov}")
