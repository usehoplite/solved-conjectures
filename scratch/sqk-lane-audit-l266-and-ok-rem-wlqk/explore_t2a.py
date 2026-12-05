from fractions import Fraction
import itertools
import random

def is_acyclic(adj, subset):
    rem = subset
    while rem:
        found = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (adj[u] & rem) == 0:
                found = lsb
                break
            m ^= lsb
        if not found:
            return False
        rem ^= found
    return True

def indep_sets(adj, subset):
    verts = [i for i in range(len(adj)) if (subset >> i) & 1]
    res = []
    def bt(idx, cur, forbid):
        if idx == len(verts):
            if cur:
                res.append(cur)
            return
        bt(idx + 1, cur, forbid)
        v = verts[idx]
        if not ((forbid >> v) & 1):
            nb = adj[v]
            for u in verts:
                if (adj[u] >> v) & 1:
                    nb |= (1 << u)
            bt(idx + 1, cur | (1 << v), forbid | nb | (1 << v))
    bt(0, 0, 0)
    return res

def out_nb(adj, S):
    m = S
    res = 0
    while m:
        lsb = m & -m
        u = lsb.bit_length() - 1
        res |= adj[u]
        m ^= lsb
    return res & ~S

def check_2step_lp_feasible(adj, n):
    from scipy.optimize import linprog
    full = (1 << n) - 1
    iss = indep_sets(adj, full)
    A_ub = []
    b_ub = []
    for S in iss:
        N = out_nb(adj, S)
        row = [0.0] * (n + 1)
        for i in range(n):
            if (S >> i) & 1:
                row[i] += 1.0
            if (N >> i) & 1:
                row[i] -= 1.0
        row[n] = 1.0
        A_ub.append(row)
        b_ub.append(0.0)
        rem = full & ~(S | N)
        if is_acyclic(adj, rem):
            row2 = [0.0] * (n + 1)
            for i in range(n):
                if (N >> i) & 1:
                    row2[i] -= 1.0
            row2[n] = 1.0
            A_ub.append(row2)
            b_ub.append(-0.5)
        else:
            iss2 = indep_sets(adj, rem)
            for S2 in iss2:
                N2 = out_nb(adj, S2) & rem
                rem2 = rem & ~(S2 | N2)
                if is_acyclic(adj, rem2):
                    row3 = [0.0] * (n + 1)
                    for i in range(n):
                        if (N >> i) & 1:
                            row3[i] -= 1.0
                        if (N2 >> i) & 1:
                            row3[i] -= 1.0
                    row3[n] = 1.0
                    A_ub.append(row3)
                    b_ub.append(-0.5)
    c = [0.0] * n + [-1.0]
    A_eq = [[1.0] * n + [0.0]]
    b_eq = [1.0]
    bounds = [(0.0, 1.0)] * n + [(None, 1.0)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    if res.success and res.x[n] > 1e-9:
        return True, res.x[:n], res.x[n]
    return False, None, 0.0

def test_n6():
    print("Testing 6000 random 6-vertex oriented digraphs (including tournaments) under 2-step acyclic-remainder peeling...")
    rng = random.Random(42)
    survivors = 0
    tested = 0
    for p in [1.0, 0.9, 0.8, 0.7, 0.6, 0.5]:
        for _ in range(1000):
            adj = [0] * 6
            for i in range(6):
                for j in range(i + 1, 6):
                    if rng.random() < p:
                        if rng.random() < 0.5:
                            adj[i] |= (1 << j)
                        else:
                            adj[j] |= (1 << i)
            if any(adj[i] == 0 for i in range(6)):
                continue
            tested += 1
            feas, w, eps = check_2step_lp_feasible(adj, 6)
            if feas:
                survivors += 1
                if survivors <= 5:
                    print(f"  SURVIVOR (p={p}): adj={adj}, eps={eps:.6f}, w={[round(x,4) for x in w]}")
    print(f"Done n=6: tested={tested}, survivors={survivors}")

def test_n7():
    print("Testing 2100 random 7-vertex oriented digraphs under 2-step acyclic-remainder peeling...")
    rng = random.Random(123)
    survivors = 0
    tested = 0
    for p in [1.0, 0.85, 0.7]:
        for _ in range(700):
            adj = [0] * 7
            for i in range(7):
                for j in range(i + 1, 7):
                    if rng.random() < p:
                        if rng.random() < 0.5:
                            adj[i] |= (1 << j)
                        else:
                            adj[j] |= (1 << i)
            if any(adj[i] == 0 for i in range(7)):
                continue
            tested += 1
            feas, w, eps = check_2step_lp_feasible(adj, 7)
            if feas:
                survivors += 1
                if survivors <= 3:
                    print(f"  SURVIVOR n=7 (p={p}): adj={adj}, eps={eps:.6f}, w={[round(x,4) for x in w]}")
    print(f"Done n=7: tested={tested}, survivors={survivors}")

if __name__ == "__main__":
    test_n6()
    test_n7()
