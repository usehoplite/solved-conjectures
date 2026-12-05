from itertools import combinations
from fractions import Fraction
import random

# ============================================================
# PART A: 6-vertex kernel-admitting Delta^- <= 2 SF digraph
# ============================================================
def test_6v_kswap():
    n = 6
    adj = [set() for _ in range(n)]
    edges = [(0,1),(1,2),(2,0), (0,3),(1,4),(2,5), (3,1),(4,2),(5,0)]
    for u, v in edges:
        adj[u].add(v)
    in_deg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
    print("=== PART A: 6-vertex K-swap witness ===")
    print("in-degrees:", in_deg)

    def is_indep(S):
        return all(v not in adj[u] for u in S for v in S)
    def n1(S):
        res = set(S)
        for u in S: res |= adj[u]
        return res
    def n2(S):
        s1 = n1(S)
        res = set(s1)
        for u in s1: res |= adj[u]
        return res

    qks = [set(S) for r in range(1, n+1) for S in combinations(range(n), r) if is_indep(S) and len(n2(S)) == n]
    K = {3, 4, 5}
    print("Is K={3,4,5} a kernel?", is_indep(K) and len(n1(K)) == n)
    k_mates = [sorted(Q) for Q in qks if Q.isdisjoint(K)]
    print("QKs disjoint from K:", k_mates)
    sp_pairs = []
    for i, Q0 in enumerate(qks):
        for Q1 in qks[i+1:]:
            if Q0.isdisjoint(Q1) and len(n1(Q0) | n1(Q1)) == n:
                sp_pairs.append((sorted(Q0), sorted(Q1)))
    print("Strong-P pairs:", sp_pairs)
    def has_kernel(verts):
        verts = set(verts)
        for r in range(1, len(verts)+1):
            for S in combinations(sorted(verts), r):
                if is_indep(S):
                    cov = set(S)
                    for u in S: cov |= (adj[u] & verts)
                    if len(cov) == len(verts):
                        return list(S)
        return None
    comp_k = [(sorted(Q0), has_kernel(set(range(n)) - Q0)) for Q0 in qks if has_kernel(set(range(n)) - Q0) is not None]
    print("Q0 with kernel in D-Q0:", comp_k)

# ============================================================
# PART B: Test the remaining |B|=4 C4-proxy-cycle subcase
# ============================================================
def check_alpha2_and_kings(n, adj):
    for a, b, c in combinations(range(n), 3):
        if (b not in adj[a] and a not in adj[b] and
            c not in adj[a] and a not in adj[c] and
            c not in adj[b] and b not in adj[c]):
            return False, None
    kings = set()
    for v in range(n):
        s1 = {v} | adj[v]
        s2 = set(s1)
        for u in s1: s2 |= adj[u]
        if len(s2) == n:
            kings.add(v)
    return True, kings

def all_qks(n, adj):
    def is_indep(S):
        return all(v not in adj[u] for u in S for v in S)
    def n2(S):
        s1 = set(S)
        for u in S: s1 |= adj[u]
        s2 = set(s1)
        for u in s1: s2 |= adj[u]
        return s2
    res = []
    for r in range(1, 3):
        for S in combinations(range(n), r):
            if is_indep(S) and len(n2(S)) == n:
                res.append(frozenset(S))
    return res

def test_b4_subcase():
    print("\n=== PART B: |B|=4 C4-proxy-cycle remaining subcase ===")
    rng = random.Random(42)
    found = 0
    for trial in range(2000):
        n = 10
        adj = [set() for _ in range(n)]
        for i in range(4):
            adj[i].add((i+1)%4)
        for b in [0,1,2]: adj[4].add(b)
        for b in [1,2,3]: adj[5].add(b)
        adj[0].add(6)
        for b in [1,2,3]: adj[6].add(b)
        for r in [7,8,9]:
            adj[r].add(4)
            adj[1].add(r)
            adj[r].add(0)
            if rng.random() < 0.5: adj[r].add(2)
            if rng.random() < 0.5: adj[r].add(3)
        adj[7].add(8); adj[8].add(9); adj[9].add(7)
        for r in [7,8,9]: adj[5].add(r)
        adj[6].add(5)
        adj[4].add(5)
        for r in [7,8,9]:
            choice = rng.choice([0, 1, 2])
            if choice == 0: adj[6].add(r)
            elif choice == 1: adj[r].add(6)
        ok, kings = check_alpha2_and_kings(n, adj)
        if not ok: continue
        if kings != set(range(4, n)): continue
        def n2(S):
            s1 = set(S)
            for u in S: s1 |= adj[u]
            s2 = set(s1)
            for u in s1: s2 |= adj[u]
            return s2
        if len(n2({0,2})) == n or len(n2({1,3})) == n: continue
        found += 1
        if found <= 3:
            qks = all_qks(n, adj)
            print(f"Found strict instance #{found}: |QKs|={len(qks)}")
            p = {0:3, 1:2, 2:2, 3:2, 4:1, 5:1, 6:10, 7:10, 8:10, 9:10}
            P_tot = sum(p.values())
            best = max((sum(p[v] for v in (set(Q) | set().union(*(adj[u] for u in Q)))), sorted(Q)) for Q in qks)
            print(f"  P_tot={P_tot}, half={P_tot/2}, best single QK={best}")
            for r in [7,8,9]:
                b_miss = [b for b in [0,2] if b not in adj[r]]
                print(f"    r={r}: adj[r]&B={sorted(adj[r]&{0,1,2,3})}, I0_miss={b_miss}")
    print(f"Total strict instances found: {found}")

test_6v_kswap()
test_b4_subcase()
