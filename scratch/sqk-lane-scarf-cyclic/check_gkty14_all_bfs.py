from fractions import Fraction
from itertools import combinations

def solve_linear(A, b):
    """Exact Gaussian elimination over Fraction. Returns x if unique solution exists, else None."""
    m = len(b)
    M = [[Fraction(A[i][j]) for j in range(m)] + [Fraction(b[i])] for i in range(m)]
    for col in range(m):
        piv = None
        for r in range(col, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, m + 1):
            M[col][j] /= pv
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                for j in range(col, m + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][m] for i in range(m)]

# GKTY-14 (Paley_7+):
# Minimal QKs: F_k = {k} U {q_{(k-1)%7}, q_{(k-2)%7}, q_{(k-4)%7}}
# Cyclic Fano preference at q_v: F_{(v+4)%7} > F_{(v+2)%7} > F_{(v+1)%7} > all non-minimal QKs.
F = []
for k in range(7):
    sinks = {(k - 1) % 7, (k - 2) % 7, (k - 4) % 7}
    F.append(sinks)

# Rank of F_k at sink v (higher = better)
rank = [[0] * 7 for _ in range(7)]
for v in range(7):
    rank[v][(v + 1) % 7] = 1
    rank[v][(v + 2) % 7] = 2
    rank[v][(v + 4) % 7] = 3

# Enumerate ALL basic feasible solutions on the 7 minimal QKs (7 sinks, 7 columns -> at most sum C(7,k)*C(7,k) bases)
# Actually: any BFS of A_sinks x <= 1, x >= 0 on 7 columns has support S (size k) and tight sinks T (size k)
# such that A_{T, S} is invertible and x_S = A_{T, S}^{-1} 1 >= 0, A x <= 1.
# (Notice kings k are only in F_k, so if x_k = 1, all 3 sinks of F_k are ALSO tight!)
dom_solutions = []
seen = set()
for k in range(1, 8):
    for S in combinations(range(7), k):
        for T in combinations(range(7), k):
            subA = [[1 if t in F[s] else 0 for s in S] for t in T]
            xS = solve_linear(subA, [1] * k)
            if xS is None:
                continue
            if any(v < 0 for v in xS):
                continue
            x = [Fraction(0)] * 7
            for s, val in zip(S, xS):
                x[s] = val
            # Check feasibility on all 7 sinks
            row_sum = [sum(x[s] for s in range(7) if v in F[s]) for v in range(7)]
            if any(rs > 1 for rs in row_sum):
                continue
            key = tuple(x)
            if key in seen:
                continue
            seen.add(key)
            supp = [s for s in range(7) if x[s] > 0]
            tight_sinks = [v for v in range(7) if row_sum[v] == 1]
            # Check domination of ALL 7 minimal QKs!
            # (King row s is tight iff x[s] == 1, which only dominates F_s itself.)
            all_dom = True
            for q in range(7):
                q_dom = (x[q] == 1)
                if not q_dom:
                    for v in tight_sinks:
                        if v in F[q]:
                            min_r = min(rank[v][s] for s in supp if v in F[s])
                            if min_r >= rank[v][q]:
                                q_dom = True
                                break
                if not q_dom:
                    all_dom = False
                    break
            if all_dom:
                dom_solutions.append((sum(x), x))

print(f"Total distinct minimal-QK BFSs checked: {len(seen)}")
print(f"Total dominating BFSs on GKTY-14 under Cyclic Fano Order: {len(dom_solutions)}")
for sx, x in dom_solutions:
    print(f"  sum(x) = {sx} (maxP = {Fraction(1)/sx}), x = {[str(v) for v in x]}")
