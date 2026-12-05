from fractions import Fraction
import random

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

def solve_strongsim_only_p(n, adj, qks):
    # Only p weights (delta = 0): max t s.t. sum_{Q: v in N+[Q]} mu_Q >= t
    m = len(qks)
    A = []
    for v in range(n):
        row = []
        for Q in qks:
            cov = any(q == v or ((adj[q] >> v) & 1) for q in Q)
            row.append(Fraction(1 if cov else 0))
        A.append(row)
    num_vars = n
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

# Test 1: Abstract Outcome II with S_w' != empty!
# Suppose P = K_P U S_w U S_w' (no v* in P), where:
#   - S_w = {0, 1, 2} (C_3: 0->1->2->0),
#   - S_w' = {3} (b_univ in B_P, w -> 3, and 3 has NO v*-avoiding QK containing 3!),
#   - K_P = {4, 5, 6},
#   - w = 7 (not in P, w -> 3, w non-adj to {0,1,2}).
# Allowed v*-avoiding QKs:
#   - {k} for k in K_P, {k, u} for non-adj k in K_P, u in P
#   - {w} (covers {3} and whatever w -> K_P)
#   - {w, b} for b in {0, 1, 2} (covers {3} U N+[b])
# Can StrongSim on P = {0..6} fail (< 1/2) if 3 has NO QK containing 3?!
def test_outcome2_abstract():
    # Make 3 -> {0, 1, 2, 4, 5, 6} (3 beats everyone in P!),
    # K_P = {4, 5, 6} (4->5->6->4), and {0,1,2} -> {4,5,6}? No, if {0,1,2} -> K_P then {w, b} covers K_P!
    # So make K_P -> {0,1,2} and 3 -> K_P, 3 -> {0,1,2}!
    # Wait: if w -> 3 and w non-adj to {0,1,2}, w -> K_P? Suppose K_P -> w (so w covers ONLY 3 in P!).
    # Check if StrongSim on P = {0..6} with QKs = {4},{5},{6},{w},{w,0},{w,1},{w,2} is < 1/2!
    n = 8 # 0,1,2=S_w; 3=S_w'; 4,5,6=K_P; 7=w
    adj = [0] * n
    edges = [
        (0,1),(1,2),(2,0),
        (3,0),(3,1),(3,2),(3,4),(3,5),(3,6),
        (4,5),(5,6),(6,4),
        (4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(6,0),(6,1),(6,2),
        (7,3), (4,7),(5,7),(6,7),
    ]
    for u, v in edges:
        adj[u] |= (1 << v)
    qks = [(4,),(5,),(6,),(7,),(7,0),(7,1),(7,2)]
    # Restrict p to P = {0..6} (exclude vertex 7 from constraints by only checking 0..6):
    # Actually just add a dummy check on P={0..6}
    t_p = solve_strongsim_only_p(7, [adj[u] & 127 for u in range(8)], qks)
    print("Test 1a (Outcome II abstract, K_P -> S_w, S_w'={3} -> all): t_p =", t_p)

    # Now flip K_P <-> S_w so that K_P covers fewer of S_w (e.g. mixed, like a tournament)!
    # Even simpler: try random orientations between K_P and S_w, keeping 3 -> all and w -> 3 only!
    rng = random.Random(101)
    min_t = Fraction(1)
    for _ in range(50):
        adj2 = [0] * n
        for u, v in [(0,1),(1,2),(2,0),(3,0),(3,1),(3,2),(3,4),(3,5),(3,6),(4,5),(5,6),(6,4),(7,3),(4,7),(5,7),(6,7)]:
            adj2[u] |= (1 << v)
        for b in [0,1,2]:
            for k in [4,5,6]:
                if rng.random() < 0.5:
                    adj2[b] |= (1 << k)
                else:
                    adj2[k] |= (1 << b)
        t = solve_strongsim_only_p(7, [adj2[u] & 127 for u in range(8)], qks)
        if t < min_t:
            min_t = t
    print("Test 1b (Outcome II abstract, 50 random K_P<->S_w): min t_p =", min_t)

test_outcome2_abstract()
