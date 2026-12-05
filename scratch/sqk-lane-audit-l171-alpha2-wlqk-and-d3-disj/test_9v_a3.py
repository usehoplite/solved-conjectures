def analyze(n, arcs, names=None):
    out = [0]*n; inn = [0]*n
    for u, v in arcs:
        if u != v:
            out[u] |= 1 << v
            inn[v] |= 1 << u
    def np(S):
        r = S
        for i in range(n):
            if (S >> i) & 1: r |= out[i]
        return r
    def is_indep(S):
        for i in range(n):
            if ((S >> i) & 1) and (out[i] & S): return False
        return True
    allm = (1 << n) - 1
    qks = [S for S in range(1, 1 << n) if is_indep(S) and np(np(S)) == allm]
    alpha = max(S.bit_count() for S in range(1, 1 << n) if is_indep(S))
    disj = [(q1, q2) for i, q1 in enumerate(qks) for q2 in qks[i+1:] if (q1 & q2) == 0]
    sf = all(inn[i] > 0 for i in range(n))
    print(f"n={n} sf={sf} alpha={alpha} #QKs={len(qks)} #disj={len(disj)}")
    if names:
        for q in qks:
            print("  QK:", [names[i] for i in range(n) if (q >> i) & 1])
    return sf, alpha, qks, disj

names = ["a","b","c","a1","b1","c1","ra","rb","rc"]
base_arcs = [
    (3,0), (4,1), (5,2),
    (3,4), (4,3), (4,5), (5,4), (5,3), (3,5),
    (0,6), (1,7), (2,8),
    (6,7), (7,8), (8,6),
    (6,4), (6,5), (7,3), (7,5), (8,3), (8,4),
    (3,6), (4,7), (5,8),
]
print("=== Base 9v ===")
analyze(9, base_arcs, names)

# Try removing/adding symmetric arcs in Z_3-invariant way to kill ALL disjoint pairs while keeping alpha=3!
print("=== Searching Z_3-symmetric 9v (a,b,c; a1,b1,c1; ra,rb,rc) ===")
# Possible Z_3-symmetric arc orbits among 3 triples (0,1,2), (3,4,5), (6,7,8):
# Each orbit is (group1, group2, shift in {0,1,2})
orbits = []
for g1 in range(3):
    for g2 in range(3):
        for sh in range(3):
            if g1 == g2 and sh == 0: continue
            orbits.append((g1, g2, sh))

# Fix: T={0,1,2} independent (no g1=0,g2=0), and no vertex points to >=2 of T!
# Let's test random Z3-symmetric combinations with T independent
import random
rng = random.Random(42)
best = 999
for trial in range(5000):
    arcs = []
    for (g1, g2, sh) in orbits:
        if g1 == 0 and g2 == 0: continue
        # keep in-deg of T from each group <= 1
        if g2 == 0 and sh != 0: continue
        if rng.random() < 0.5:
            for k in range(3):
                arcs.append((3*g1 + k, 3*g2 + (k + sh) % 3))
    out = [0]*9; inn = [0]*9
    for u, v in arcs: out[u] |= 1<<v; inn[v] |= 1<<u
    if not all(inn[i] > 0 for i in range(9)): continue
    def np(S):
        r = S
        for i in range(9):
            if (S>>i)&1: r |= out[i]
        return r
    def is_indep(S):
        for i in range(9):
            if ((S>>i)&1) and (out[i]&S): return False
        return True
    alpha = max(S.bit_count() for S in range(1, 512) if is_indep(S))
    if alpha > 3: continue
    qks = [S for S in range(1, 512) if is_indep(S) and np(np(S)) == 511]
    disj = sum(1 for i, q1 in enumerate(qks) for q2 in qks[i+1:] if (q1 & q2) == 0)
    if disj < best:
        best = disj
        print(f"  trial {trial}: alpha={alpha} #QKs={len(qks)} #disj={disj}")
        if disj == 0:
            print("  *** FOUND 0-DISJ-QK ALPHA<=3 WITNESS!! ***")
            print("  arcs:", arcs)
            for q in qks:
                print("    QK:", [names[i] for i in range(9) if (q>>i)&1])
            break
