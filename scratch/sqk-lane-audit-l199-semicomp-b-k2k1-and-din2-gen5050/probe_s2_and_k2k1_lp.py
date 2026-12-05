import random
from fractions import Fraction

def kings_and_U(n, adj):
    U = []
    K = []
    full = (1 << n) - 1
    for u in range(n):
        reach = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            reach |= adj[v]
            m ^= lsb
        uncov = full ^ reach
        U.append(uncov)
        if uncov == 0:
            K.append(u)
    return K, U

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def max_indep_size_le_2(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    for a in range(n):
        for b in range(a + 1, n):
            if (undir[a] >> b) & 1:
                continue
            for c in range(b + 1, n):
                if not ((undir[a] >> c) & 1) and not ((undir[b] >> c) & 1):
                    return False
    return True

def all_qks(n, adj):
    full = (1 << n) - 1
    reach2 = []
    for u in range(n):
        r = (1 << u) | adj[u]
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r |= adj[v]
            m ^= lsb
        reach2.append(r)
    qks = []
    for u in range(n):
        if reach2[u] == full:
            qks.append((u,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (reach2[u] | reach2[v]) == full:
                qks.append((u, v))
    return qks

def solve_jss_exact(n, adj, qks):
    m = len(qks)
    A = []
    for v in range(n):
        A.append([Fraction(0 if v in Q else 1) for Q in qks])
    for v in range(n):
        row = []
        for Q in qks:
            cov = any(q == v or ((adj[q] >> v) & 1) for q in Q)
            row.append(Fraction(1 if cov else 0))
        A.append(row)
    num_vars = 2 * n
    num_cons = m
    cols = num_vars + num_cons + 1
    tab = []
    for j in range(m):
        row = [A[i][j] for i in range(num_vars)] + [Fraction(0)] * num_cons + [Fraction(1)]
        row[num_vars + j] = Fraction(1)
        tab.append(row)
    obj = [Fraction(-1)] * num_vars + [Fraction(0)] * (num_cons + 1)
    tab.append(obj)
    basis = [num_vars + j for j in range(m)]
    while True:
        enter = -1
        for c in range(cols - 1):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][cols - 1] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        if leave == -1:
            return Fraction(0)
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                factor = tab[r][enter]
                tab[r] = [tab[r][c] - factor * tab[leave][c] for c in range(cols)]
        basis[leave] = enter
    return Fraction(1) / tab[m][cols - 1]

# Part 1: Test S2-heavy semicomplete-B digraphs where S2 = {0,1,2} (C_3),
# each b in S2 has its OWN z_b in U(b) (pairwise disjoint U(b), so NO common v* at all!).
# Example: S2 = {0,1,2} (0->1->2->0), Z = {3,4,5} where z_0=3, z_1=4, z_2=5.
# b not adjacent to z_b, so {0,3}, {1,4}, {2,5} are independent pairs!
# To keep alpha<=2, Z={3,4,5} MUST be a clique (say 3->4->5->3), and for b != i, b and z_i are adjacent!
# Specifically, to make z_0 in U(0): 0 not-> 3, 1 not-> 3 (so 3 -> 1), and 0 has no other out-neighbors going to 3.
# Let's construct this 6-vertex digraph (and a 7-vertex version with K_P vertex 6)!
def test_disjoint_U_S2():
    # 6 vertices: B = {0,1,2} (0->1->2->0), K = {3,4,5} (3->4->5->3)
    # Non-edges: {0,3}, {1,4}, {2,5} (a matching of 3 non-edges!)
    # For 3 in U(0): 0's out-neighbors can't go to 3.
    # 0->1, so 3->1 (not 1->3). By symmetry: 3->1, 4->2, 5->0!
    # What about 0 and 4? 0->4? If 0->4, then 0->4->5 (ok), 4 not->3 so 0 doesn't 2-reach 3!
    # Check: 0->1, 0->4, 5->0 (so N^+(0) = {1, 4}, N^{++}(0) = {2, 5} => U(0) = {3}!!).
    # By C_3 symmetry:
    #   0 -> {1, 4}, 1 -> {2, 5}, 2 -> {0, 3}
    #   3 -> {4, 1}, 4 -> {5, 2}, 5 -> {3, 0}
    # Wait: check K(D)! N^+(3) = {4, 1}, N^{++}(3) = {5, 2} => U(3) = {0}! So 3 is ALSO in B!
    # To make 3,4,5 in K(D), add digons 3->5, 4->3, 5->4? No, if 3->5 then 3->5->0 2-reaches 0!
    # Check: 3->4, 4->5, 5->3 AND 3->5, 4->3, 5->4 (all digons in Z) => 0->4->3 would 2-reach 3!
    # So instead, 3->1->2->0? No, distance 3. Add a vertex 6 in K(D) with Z -> 6 -> B, B -> ... wait:
    # If Z -> 6 and 6 -> B, then 3 -> 6 -> 0 2-reaches 0, so Z subseteq K(D)!
    # And if 6 -> 0,1,2 and 0,1,2 -> ... wait if 6 -> 0,1,2 and 0,1,2 not-> 6, then 0 doesn't 2-reach 3!
    n = 7
    adj = [0] * n
    edges = [
        (0,1),(1,2),(2,0),
        (3,4),(4,5),(5,3),
        (0,4),(1,5),(2,3),
        (3,1),(4,2),(5,0),
        (3,6),(4,6),(5,6),
        (6,0),(6,1),(6,2),
    ]
    for u, v in edges:
        adj[u] |= (1 << v)
    K, U = kings_and_U(n, adj)
    B = [v for v in range(n) if v not in K]
    b_semi = all(((adj[u] >> v) & 1) or ((adj[v] >> u) & 1) for u in B for v in B if u != v)
    qks = all_qks(n, adj)
    t_star = solve_jss_exact(n, adj, qks)
    print("=== Disjoint-U S2 test (7v, B=C_3, U(0)={3}, U(1)={4}, U(2)={5}) ===")
    print("  SF:", is_source_free(n, adj), "alpha<=2:", max_indep_size_le_2(n, adj))
    print("  K:", K, "B:", B, "B semicomplete:", b_semi)
    print("  U:", [(i, [j for j in range(n) if (U[i] >> j) & 1]) for i in range(n)])
    print("  |QKs|:", len(qks), "QKs:", qks)
    print("  Exact JSS t* =", t_star)

test_disjoint_U_S2()

# Part 2: Check W7_K2K1_15_31 (n=7, tournament minus {(0,1),(0,2)}, 1->2, w=[9,5,7,3,4,1,2])
# And check ALL possible ways to embed W7_K2K1_15_31 into a real source-free alpha<=2 digraph with B={0,1,2}!
def test_W7_K2K1():
    # Let's reconstruct W7_K2K1_15_31!
    # B = {0, 1, 2}, non-edges {0,1} and {0,2}, 1->2 (so B = K_2 + K_1).
    # K_P = {3, 4, 5, 6}, weights w = [9, 5, 7, 3, 4, 1, 2], sum = 31.
    # Let's check if a random/targeted tournament on {0..6} minus {(0,1),(0,2)} achieves max cov = 15.
    # Wait: in a real digraph, if b in B={0,1,2} has U(b) subseteq K(D),
    # EVERY z in U(0) is either non-adjacent to 0 (so {0, z} is a QK!) OR z -> 0!
    # Wait: if U(0), U(1), U(2) are PAIRWISE DISJOINT:
    # Take z0 in U(0), z1 in U(1), z2 in U(2) (all in K(D) or B!).
    # Let's sample 200 random real alpha<=2 digraphs with B = K_2 + K_1 (|B|=3) and pairwise disjoint U(0), U(1), U(2),
    # and compute their exact JSS t*!
    rng = random.Random(202)
    cnt = 0
    min_t = Fraction(1)
    for _ in range(20000):
        n = rng.randint(6, 9)
        adj = [0] * n
        # Force B_cand = {0,1,2} with 1->2 and non-edges {0,1},{0,2}
        adj[1] |= (1 << 2)
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in ((0, 1), (0, 2), (1, 2)):
                    continue
                r = rng.random()
                if r < 0.08:
                    continue  # non-edge
                elif r < 0.18:
                    adj[u] |= (1 << v); adj[v] |= (1 << u)
                elif r < 0.59:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if not is_source_free(n, adj) or not max_indep_size_le_2(n, adj):
            continue
        K, U = kings_and_U(n, adj)
        B = [v for v in range(n) if v not in K]
        if B != [0, 1, 2]:
            continue
        if (U[0] & U[1]) or (U[0] & U[2]) or (U[1] & U[2]):
            continue
        qks = all_qks(n, adj)
        t = solve_jss_exact(n, adj, qks)
        cnt += 1
        if t < min_t:
            min_t = t
        if cnt >= 60:
            break
    print(f"\nPairwise-disjoint-U K2+K1 (|B|=3) real alpha<=2 digraphs: tested={cnt}, min exact JSS t*={min_t}")

test_W7_K2K1()
