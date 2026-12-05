from fractions import Fraction
import random
from itertools import combinations

def sources(verts, adj):
    vset = set(verts)
    indeg = {v: 0 for v in verts}
    for u in verts:
        for w in adj[u]:
            if w in vset:
                indeg[w] += 1
    return [v for v in verts if indeg[v] == 0]

print("=== 1. H_6 NAIVE VS FULL-COVERAGE RECURSION ===")
adj6 = {0:[1], 1:[2], 2:[3], 3:[4], 4:[2,5], 5:[4]}
S0 = sources(range(6), adj6)
H1 = [v for v in range(6) if v not in set(S0) | set(adj6[0])]
H_no_S0 = [v for v in range(6) if v not in S0]
S1 = sources(H_no_S0, adj6)
H2 = [v for v in H_no_S0 if v not in set(S1) | set(adj6[1])]
print("S0:", S0, "H1:", H1, "S(H1):", sources(H1, adj6))
print("S1:", S1, "H2:", H2, "S(H2):", sources(H2, adj6))

naive_mix = [({0,4}, Fraction(1,4)), ({0,2,5}, Fraction(1,4)),
             ({1,4}, Fraction(1,4)), ({1,5}, Fraction(1,4))]
print("Naive mixture:")
for v in range(6):
    pin = sum(p for Q, p in naive_mix if v in Q)
    pcov = sum(p for Q, p in naive_mix if v in Q or any(v in adj6[q] for q in Q))
    print(f"  v={v}: Pr[in Q]={pin}, Pr[in N+[Q]]={pcov}")

fc_mix = [
    ({0,4}, Fraction(1,4)), ({0,2,5}, Fraction(1,4)),
    ({1,3,5}, Fraction(1,8)), ({1,3}, Fraction(1,8)),
    ({1,4}, Fraction(1,8)), ({1,5}, Fraction(1,8)),
]
print("Full-Coverage mixture:")
for v in range(6):
    pin = sum(p for Q, p in fc_mix if v in Q)
    pcov = sum(p for Q, p in fc_mix if v in Q or any(v in adj6[q] for q in Q))
    print(f"  v={v}: Pr[in Q]={pin}, Pr[in N+[Q]]={pcov}")
    assert pin <= Fraction(1,2) and pcov >= Fraction(1,2)

print("\n=== 2. CHECKING NON-ADJACENT STRUCTURE FOR |B|>=1 SEMICOMPLETE-B ===")
def is_alpha2(n, adj):
    undir = [set(adj[v]) for v in range(n)]
    for u in range(n):
        for w in adj[u]:
            undir[w].add(u)
    for a, b, c in combinations(range(n), 3):
        if b not in undir[a] and c not in undir[a] and c not in undir[b]:
            return False
    return True

def kings(n, adj):
    ks = []
    for u in range(n):
        r1 = set(adj[u]) | {u}
        r2 = set(r1)
        for x in adj[u]:
            r2 |= set(adj[x])
        if len(r2) == n:
            ks.append(u)
    return set(ks)

def in_neigh(n, adj):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for w in adj[u]:
            inn[w].add(u)
    return inn

def has_gid_or_gnid(n, adj):
    inn = in_neigh(n, adj)
    undir = [set(adj[v]) | inn[v] for v in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            sf = all(len(inn[w] - {v}) >= 1 for w in range(n) if w != v)
            if not sf:
                continue
            if v in adj[u]:
                if (inn[u] - {v}) <= inn[v]:
                    return ("GID", u, v)
            elif u not in adj[v]:
                if inn[u] <= inn[v] and undir[v] <= undir[u]:
                    return ("GNID", u, v)
    return None

rng = random.Random(42)
case1_cnt = 0
case2_cnt = 0
found_examples = []
for trial in range(5000):
    n = rng.choice([6, 7, 8, 9])
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            r = rng.random()
            if r < 0.45:
                adj[i].add(j)
            elif r < 0.90:
                adj[j].add(i)
            else:
                adj[i].add(j)
                adj[j].add(i)
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    rng.shuffle(pairs)
    for i, j in pairs[:rng.randint(1, n)]:
        old_ij = j in adj[i]
        old_ji = i in adj[j]
        adj[i].discard(j)
        adj[j].discard(i)
        if not is_alpha2(n, adj):
            if old_ij: adj[i].add(j)
            if old_ji: adj[j].add(i)
    inn = in_neigh(n, adj)
    if min(len(inn[v]) for v in range(n)) < 2:
        continue
    K = kings(n, adj)
    B = set(range(n)) - K
    if not B:
        continue
    if any(b2 not in adj[b1] and b1 not in adj[b2] for b1, b2 in combinations(B, 2)):
        continue
    if has_gid_or_gnid(n, adj) is not None:
        continue
    undir = [adj[v] | inn[v] for v in range(n)]
    for u in B:
        Bu = set(range(n)) - undir[u] - {u}
        if len(Bu) == 1:
            vstar = next(iter(Bu))
            r2 = {u} | adj[u]
            for x in adj[u]:
                r2 |= adj[x]
            Uu = set(range(n)) - r2
            if vstar in Uu:
                case1_cnt += 1
            else:
                case2_cnt += 1
            if len(found_examples) < 5:
                found_examples.append((n, u, vstar, Uu, [sorted(a) for a in adj]))

print(f"Found Case I (v* in U(u)): {case1_cnt}, Case II (v* not in U(u)): {case2_cnt}")
for ex in found_examples:
    print("  Example:", ex[:4])
