import itertools
import random

def N1_closed(adj, S):
    res = S
    m = S
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def N2_closed(adj, S):
    return N1_closed(adj, N1_closed(adj, S))

def has_100_qk(adj, n, T):
    full = (1 << n) - 1
    def bt(v, cur, forbid):
        if v == n:
            if cur and N2_closed(adj, cur) == full and (N1_closed(adj, cur) & T) == T:
                return True
            return False
        if bt(v + 1, cur, forbid):
            return True
        if not ((forbid >> v) & 1):
            nb = adj[v]
            for u in range(n):
                if (adj[u] >> v) & 1:
                    nb |= (1 << u)
            if bt(v + 1, cur | (1 << v), forbid | nb | (1 << v)):
                return True
        return False
    return bt(0, 0, 0)

def test_digon_n4_exhaustive():
    # T = {0, 1} with 0 <-> 1. Remaining vertices {2, 3}.
    # Directed pairs involving at least one of {2, 3}: 10 ordered pairs! 2^10 = 1024 digraphs!
    ordered_pairs = [(i, j) for i in range(4) for j in range(4) if i != j and not (i < 2 and j < 2)]
    assert len(ordered_pairs) == 10
    fails = 0
    for mask in range(1 << 10):
        adj = [2, 1, 0, 0]
        for idx, (i, j) in enumerate(ordered_pairs):
            if (mask >> idx) & 1:
                adj[i] |= (1 << j)
        if not has_100_qk(adj, 4, 3):
            fails += 1
            if fails <= 3:
                print(f"FAIL n=4 T=(0<->1): adj={adj}")
    print(f"Exhaustive n=4 T=(0<->1) (1024 digraphs, arbitrary digons): fails={fails}")

def test_digon_n5_random():
    rng = random.Random(99)
    fails = 0
    for _ in range(20000):
        adj = [2, 1, 0, 0, 0]
        for i in range(5):
            for j in range(5):
                if i == j or (i < 2 and j < 2):
                    continue
                if rng.random() < 0.35:
                    adj[i] |= (1 << j)
        if not has_100_qk(adj, 5, 3):
            fails += 1
            if fails <= 3:
                print(f"FAIL n=5 T=(0<->1): adj={adj}")
    print(f"Random n=5 T=(0<->1) (20000 digraphs): fails={fails}")

def test_C4_n5_exhaustive_oriented():
    # T = {0,1,2,3} is C4: 0->1->2->3->0. Vertex 4 has 4 pairs with T, each has 3 states (none, 4->i, i->4): 3^4 = 81!
    fails = 0
    for states in itertools.product([0, 1, 2], repeat=4):
        adj = [2, 4, 8, 1, 0]
        for i, st in enumerate(states):
            if st == 1:
                adj[4] |= (1 << i)
            elif st == 2:
                adj[i] |= (1 << 4)
        if not has_100_qk(adj, 5, 15):
            fails += 1
            print(f"FAIL n=5 T=C4: adj={adj}")
    print(f"Exhaustive n=5 oriented T=C4 (81 digraphs): fails={fails}")

def test_C4_n6_oriented():
    # T = C4, vertices 4, 5: 3^9 = 19683 oriented extensions! Exhaustive!
    fails = 0
    for states in itertools.product([0, 1, 2], repeat=9):
        adj = [2, 4, 8, 1, 0, 0]
        # pairs: (4,0..3), (5,0..3), (4,5)
        pairs = [(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(4,5)]
        for (u, v), st in zip(pairs, states):
            if st == 1:
                adj[u] |= (1 << v)
            elif st == 2:
                adj[v] |= (1 << u)
        if not has_100_qk(adj, 6, 15):
            fails += 1
            if fails <= 3:
                print(f"FAIL n=6 oriented T=C4: adj={adj}")
    print(f"Exhaustive n=6 oriented T=C4 (19683 digraphs): fails={fails}")

if __name__ == "__main__":
    test_digon_n4_exhaustive()
    test_digon_n5_random()
    test_C4_n5_exhaustive_oriented()
    test_C4_n6_oriented()
