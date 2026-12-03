from fractions import Fraction

# Vertices:
# 0: v
# 1: u0, 2: u1
# 3: a2, 4: a3, 5: a4
# 6: b2, 7: b3, 8: b4
names = ['v', 'u0', 'u1', 'a2', 'a3', 'a4', 'b2', 'b3', 'b4']
n = 9
arcs = set()

def add(x, y):
    arcs.add((names.index(x), names.index(y)))

# v beats a2, a3, a4; non-adjacent to b2, b3, b4
for a in ['a2', 'a3', 'a4']:
    add('v', a)

# u0, u1 beat v and b2, b3, b4
for u in ['u0', 'u1']:
    add(u, 'v')
    for b in ['b2', 'b3', 'b4']:
        add(u, b)

# u0 -> u1
add('u0', 'u1')

# Q0={u0} beats Q2={a2,b2}, loses to Q3={a3,b3}, Q4={a4,b4}
add('u0', 'a2')
add('a3', 'u0')
add('a4', 'u0')

# Q1={u1} beats Q3={a3,b3}, Q4={a4,b4}, loses to Q2={a2,b2}
add('u1', 'a3')
add('u1', 'a4')
add('a2', 'u1')

# 3-cycles on a's and b's: a2->a3->a4->a2, b2->b3->b4->b2
add('a2', 'a3'); add('a3', 'a4'); add('a4', 'a2')
add('b2', 'b3'); add('b3', 'b4'); add('b4', 'b2')

# Make (a_i, b_j) for i != j adjacent so only {a_i, b_i} are independent!
# Specifically, make a_i -> b_j? Wait: we must NOT make Q2 cover Q4 or Q4 cover Q3!
# Check: Q2={a2,b2} should cover Q3={a3,b3} (already a2->a3, b2->b3) and NOT cover Q4={a4,b4}.
# Since a2 does NOT beat a4 (a4->a2), even if a2->b4, Q2 doesn't cover a4!
# Wait: could {a2,b2} cover Q4={a4,b4} if b2->a4? YES! So do NOT add b2->a4! Instead add a4->b2!
# Let's check for each pair (a_i, b_j) with i != j:
#   For (a2, b3): Q2={a2,b2} already covers Q3={a3,b3}, so a2->b3 is safe!
#   For (a2, b4): we want Q4={a4,b4} -> Q2={a2,b2} (already a4->a2, b4->b2), so b4->a2 is safe!
#   By cyclic symmetry: a_i -> b_{i+1} and b_{i-1} -> a_i (which is the SAME thing: a_i -> b_{i+1} and b_{i+2} -> a_i!)
add('a2', 'b3'); add('a3', 'b4'); add('a4', 'b2')
add('b4', 'a2'); add('b2', 'a3'); add('b3', 'a4')

out = [set() for _ in range(n)]
adj = [0] * n
for u, v in arcs:
    out[u].add(v)
    adj[u] |= (1 << v)
    adj[v] |= (1 << u)

def closed_out(S):
    r = set(S)
    for u in S: r |= out[u]
    return r

def two_out(S):
    return closed_out(closed_out(S))

indep = []
def dfs(i, cur, forb):
    if cur: indep.append(frozenset(cur))
    for v in range(i, n):
        if not ((forb >> v) & 1):
            dfs(v + 1, cur + [v], forb | adj[v] | (1 << v))
dfs(0, [], 0)

mis = [S for S in indep if all(not (S < T) for T in indep)]
qks = [S for S in indep if len(two_out(S)) == n]

def fmt(S):
    return "{" + ",".join(names[u] for u in sorted(S)) + "}"

print(f"n={n}, |I*|={len(indep)}, |MIS|={len(mis)}, |Q|={len(qks)}")
print("All MIS:")
for S in mis:
    print(f"  {fmt(S)}  QK={S in qks}  N+={fmt(closed_out(S))}")

# Check p* = 1/5 on Q0, Q1, Q2, Q3, Q4
Q_list = [
    frozenset({names.index('u0')}),
    frozenset({names.index('u1')}),
    frozenset({names.index('a2'), names.index('b2')}),
    frozenset({names.index('a3'), names.index('b3')}),
    frozenset({names.index('a4'), names.index('b4')}),
]
p = {Q: Fraction(1, 5) for Q in Q_list}

print("\nChecking Q0..Q4 are QKs:", [Q in qks for Q in Q_list])
print("Checking p* against ALL J in I*(D) under subset_cov:")
all_ok = True
for J in indep:
    pay = Fraction(0)
    for I, w in p.items():
        g = (1 if J <= closed_out(I) else 0) - (1 if I <= closed_out(J) else 0)
        pay += w * g
    if pay < 0:
        all_ok = False
        print(f"  BEATS p*! J={fmt(J)} (MIS={J in mis}, QK={J in qks}): payoff(p*, J) = {pay}")
    elif pay == 0:
        print(f"  TIES  p*: J={fmt(J)} (MIS={J in mis}, QK={J in qks}): payoff(p*, J) = {pay}")

print("\nIs p* a Nash equilibrium on I*(D)?", all_ok)
print("Coverage of every vertex under p*:")
for u in range(n):
    cov = sum(w for I, w in p.items() if u in closed_out(I))
    print(f"  {names[u]}: {cov} ({float(cov):.4f})")
