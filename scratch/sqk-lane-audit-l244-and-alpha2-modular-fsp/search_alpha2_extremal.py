import random
from fractions import Fraction
from probe_fsp_alpha2 import exact_simplex_max_t, all_indep_qks, max_indep_size

def min_cov_lp(n, adj):
    """Exact max t s.t. Pr[v in N^+[Q]] >= t over all indep QKs of D (no size constraint)."""
    qks = all_indep_qks(n, adj)
    if not qks:
        return Fraction(0)
    A_rows = [[1 if ((r1 >> v) & 1) else 0 for (_, r1) in qks] for v in range(n)]
    t_star, _ = exact_simplex_max_t(A_rows, [0]*len(qks), None)
    return t_star

random.seed(250)

# 1. Mycielski M4 (Grötzsch graph, 11 vertices, triangle-free, chi=4) as COMPLEMENT of D (so alpha(D) = 2!)
# Edges of Grötzsch graph on 11 vertices:
# C5: 0-1-2-3-4-0
# Shadow vertices 5..9: i+5 adjacent to neighbors of i in C5
# Apex 10: adjacent to 5..9
grotzsch_edges = set()
for i in range(5):
    u, v = i, (i + 1) % 5
    grotzsch_edges.add((min(u, v), max(u, v)))
for i in range(5):
    for nb in [(i - 1) % 5, (i + 1) % 5]:
        u, v = i + 5, nb
        grotzsch_edges.add((min(u, v), max(u, v)))
for i in range(5, 10):
    grotzsch_edges.add((i, 10))

min_gr = Fraction(1)
for trial in range(30):
    adj = [set() for _ in range(11)]
    for u in range(11):
        for v in range(u + 1, 11):
            if (u, v) not in grotzsch_edges:
                if random.random() < 0.5: adj[u].add(v)
                else: adj[v].add(u)
    assert max_indep_size(11, adj) == 2
    t = min_cov_lp(11, adj)
    if t < min_gr: min_gr = t
print(f"[1] 30 orientations of complement(Grötzsch) (n=11, alpha=2, chi_bar=4): min t* = {min_gr}")

# 2. Paley P7 + attached vertices (n=8..10, alpha=2) trying to make non-kings heavy
min_p7ext = Fraction(1)
for trial in range(50):
    extra = random.randint(1, 3)
    n = 7 + extra
    adj = [set() for _ in range(n)]
    for i in range(7):
        for d in (1, 2, 4):
            adj[i].add((i + d) % 7)
    # Make extra vertices semicomplete among themselves, and sparse/adversarial to P7
    for u in range(7, n):
        for v in range(u + 1, n):
            if random.random() < 0.5: adj[u].add(v)
            else: adj[v].add(u)
    for u in range(7, n):
        for v in range(7):
            r = random.random()
            if r < 0.3: adj[u].add(v)
            elif r < 0.6: adj[v].add(u)
            # else non-edge
    if max_indep_size(n, adj) > 2:
        continue
    t = min_cov_lp(n, adj)
    if t < min_p7ext:
        min_p7ext = t
        best_p7 = (n, [set(s) for s in adj])
print(f"[2] Paley P7 extensions (n=8..10, alpha=2): min t* = {min_p7ext}")

# 3. Greedy hill-climbing / SA on n=7,8,9 alpha<=2 digraphs to minimize t*!
best_overall = Fraction(1)
best_graph = None
for n in [6, 7, 8]:
    # Start from a tournament (or P7) and randomly flip/delete arcs preserving alpha<=2
    for restart in range(10):
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if random.random() < 0.5: adj[u].add(v)
                else: adj[v].add(u)
        cur_t = min_cov_lp(n, adj)
        for step in range(40):
            u = random.randint(0, n - 1)
            v = random.randint(0, n - 1)
            if u == v: continue
            old_uv = (v in adj[u])
            old_vu = (u in adj[v])
            # Try random state of pair (u, v): (1,0), (0,1), (0,0)
            choice = random.choice([(True, False), (False, True), (False, False)])
            if choice == (old_uv, old_vu): continue
            if choice[0]: adj[u].add(v)
            else: adj[u].discard(v)
            if choice[1]: adj[v].add(u)
            else: adj[v].discard(u)
            if max_indep_size(n, adj) > 2:
                # revert
                if old_uv: adj[u].add(v)
                else: adj[u].discard(v)
                if old_vu: adj[v].add(u)
                else: adj[v].discard(u)
                continue
            new_t = min_cov_lp(n, adj)
            if new_t <= cur_t:
                cur_t = new_t
                if cur_t < best_overall:
                    best_overall = cur_t
                    best_graph = (n, [set(s) for s in adj])
                    if cur_t < Fraction(1, 2):
                        print("!!! COUNTEREXAMPLE FOUND !!!", n, cur_t, adj)
            else:
                if old_uv: adj[u].add(v)
                else: adj[u].discard(v)
                if old_vu: adj[v].add(u)
                else: adj[v].discard(u)
print(f"[3] Hill-climbing on n=6..8 alpha<=2: min t* = {best_overall}")
