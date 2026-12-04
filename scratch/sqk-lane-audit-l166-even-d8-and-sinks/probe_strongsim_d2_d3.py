import random
from fractions import Fraction

def is_qk(adj, Q):
    n = len(adj)
    Qset = set(Q)
    for u in Qset:
        for v in adj[u]:
            if v in Qset:
                return False
    reach1 = set(Qset)
    for u in Qset:
        reach1 |= adj[u]
    reach2 = set(reach1)
    for u in reach1:
        reach2 |= adj[u]
    return len(reach2) == n

def reach1_set(adj, Q):
    r = set(Q)
    for u in Q:
        r |= adj[u]
    return r

def acyclic_kernel(adj, subset):
    """Outward 1-reaching kernel of induced acyclic subdigraph D[subset]."""
    sub = set(subset)
    in_sub = {u: set() for u in sub}
    for u in sub:
        for v in adj[u]:
            if v in sub:
                in_sub[v].add(u)
    K = set()
    rem = set(sub)
    while rem:
        sources = [u for u in rem if all(p not in rem for p in in_sub[u])]
        assert sources, "Not acyclic!"
        s = sources[0]
        K.add(s)
        rem.remove(s)
        for v in list(adj[s]):
            if v in rem:
                rem.remove(v)
    return K

def two_acyclic_qk(adj, A, B):
    """
    Given V = A u B with D[A], D[B] acyclic:
    1. K_A = outward kernel of D[A]
    2. B0 = B \ N^+(K_A), K_B = outward kernel of D[B0]
    3. Q = K_B u (K_A \ N^+(K_B))
    Check: Q is ALWAYS a QK of D!
    Wait: what if we take K_A \ N^+(K_B) vs swapping A, B?
    Let's check if Q1 (from A, B) and Q2 (from B, A) satisfy:
      - |Q1| + |Q2| <= n?
      - N^+[Q1] u N^+[Q2] = V?
    """
    KA = acyclic_kernel(adj, A)
    n_KA = set()
    for u in KA: n_KA |= adj[u]
    B0 = set(B) - n_KA
    KB = acyclic_kernel(adj, B0)
    n_KB = set()
    for u in KB: n_KB |= adj[u]
    Q = KB | (KA - n_KB)
    assert is_qk(adj, Q)
    return Q

# Test on random 2-acyclic source-free digraphs!
rng = random.Random(42)
both_cover = 0
sum_size_le_n = 0
disjoint_cnt = 0
N_TRIALS = 200
for t in range(N_TRIALS):
    n = rng.randint(6, 14)
    k = rng.randint(2, n - 2)
    A = list(range(k))
    B = list(range(k, n))
    adj = [set() for _ in range(n)]
    # DAG inside A and inside B
    for i in range(k):
        for j in range(i + 1, k):
            if rng.random() < 0.35: adj[i].add(j)
    for i in range(k, n):
        for j in range(i + 1, n):
            if rng.random() < 0.35: adj[i].add(j)
    # Cross arcs (oriented)
    for a in A:
        for b in B:
            r = rng.random()
            if r < 0.25: adj[a].add(b)
            elif r < 0.50: adj[b].add(a)
    # ensure source-free
    in_deg = [0] * n
    for u in range(n):
        for v in adj[u]: in_deg[v] += 1
    for v in range(n):
        if in_deg[v] == 0:
            # add arc from other part
            u = rng.choice(B if v in A else A)
            if v not in adj[u] and u not in adj[v]:
                adj[u].add(v)
            else:
                adj[u].discard(v); adj[v].discard(u); adj[u].add(v)
    Q1 = two_acyclic_qk(adj, A, B)
    Q2 = two_acyclic_qk(adj, B, A)
    if Q1.isdisjoint(Q2): disjoint_cnt += 1
    if len(Q1) + len(Q2) <= n: sum_size_le_n += 1
    if len(reach1_set(adj, Q1) | reach1_set(adj, Q2)) == n: both_cover += 1

print(f"2-acyclic naive (A,B)/(B,A) over {N_TRIALS} trials: disjoint={disjoint_cnt}, |Q1|+|Q2|<=n: {sum_size_le_n}, N+[Q1]uN+[Q2]=V: {both_cover}")

# Now test on F_21 and C11(1,2,4)!
from probe_sinks_and_d2 import make_f21, make_circulant

def test_2okp_cover(name, adj):
    n = len(adj)
    # Find a 2-acyclic partition or QKs
    # For F_21: (a, b) with b in {0, 1, 2}. Notice b -> b+1 is a 3-cycle, and (a,b)->(a+2^b, b) is a 7-cycle.
    # Take A = {(a, b) : a != 0 and b != 2}? Let's just find a 2-coloring greedily or check QKs!
    # Actually let's find ALL small QKs or a 2-Disjoint-QK N^+-Cover!
    # Random greedy QKs (CL)
    qks = set()
    for seed in range(500):
        order = list(range(n))
        rng.shuffle(order)
        # CL greedy
        rem = set(range(n))
        picked = []
        for v in order:
            if v in rem:
                picked.append(v)
                rem.remove(v)
                rem -= adj[v]
        # repair backwards
        Q = []
        for v in reversed(picked):
            if all(v not in adj[q] and q not in adj[v] for q in Q):
                Q.append(v)
        if is_qk(adj, Q):
            qks.add(frozenset(Q))
    qks = list(qks)
    # Check if there exist disjoint Q1, Q2 with N+[Q1] u N+[Q2] = V and |Q1|,|Q2| <= n//2
    best_pair = None
    for i in range(len(qks)):
        r1 = reach1_set(adj, qks[i])
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]):
                r2 = reach1_set(adj, qks[j])
                if len(r1 | r2) == n:
                    best_pair = (sorted(qks[i]), sorted(qks[j]), len(r1), len(r2))
                    break
        if best_pair:
            break
    print(f"{name} (n={n}, found {len(qks)} QKs): 2-Disjoint-QK N^+-Cover = {best_pair}")

test_2okp_cover("F_21", make_f21())
test_2okp_cover("C11(1,2,4)", make_circulant(11, (1, 2, 4)))
