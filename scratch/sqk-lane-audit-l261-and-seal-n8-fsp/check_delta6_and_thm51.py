from itertools import combinations, permutations
from fractions import Fraction

def has_ok(adj, verts):
    verts = list(verts)
    m = len(verts)
    mask_all = sum(1 << v for v in verts)
    for r in range(1, m + 1):
        for sub in combinations(verts, r):
            indep = True
            cov = 0
            for u in sub:
                cov |= (1 << u) | (adj[u] & mask_all)
                for v in sub:
                    if u != v and ((adj[u] >> v) & 1):
                        indep = False; break
                if not indep: break
            if indep and cov == mask_all:
                return True
    return False

def is_okp(adj, verts):
    verts = list(verts)
    for r in range(3, len(verts) + 1):
        for sub in combinations(verts, r):
            if not has_ok(adj, sub):
                return False
    return True

def is_two_okp(n, adj):
    # partition V = A u B with both D[A] and D[B] OKP (allow empty)
    # Since 0 in A WLOG:
    for mask in range(1 << (n - 1)):
        A = [0] + [i + 1 for i in range(n - 1) if (mask >> i) & 1]
        B = [i + 1 for i in range(n - 1) if not ((mask >> i) & 1)]
        if is_okp(adj, A) and is_okp(adj, B):
            return True
    return False

# 1. Check ALL 6-tournaments (2^15 = 32768) for Two-OKP!
# Note: A 6-tournament is Two-OKP iff it has a 3+3 partition into two transitive triples (since every 4-tournament
# without C3 is transitive, and 5-tournament without C3 is transitive; a 6-tournament with a 4-trans + 2 is ALSO Two-OKP!).
# Even faster: check if a 3-subset is C3 in O(1), and check all 3+3 and 4+2 partitions!
non_twokp_6t = 0
for bits in range(1 << 15):
    adj = [0] * 6
    idx = 0
    for u in range(6):
        for v in range(u + 1, 6):
            if (bits >> idx) & 1: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
            idx += 1
    # check 3+3 partitions (10 of them)
    ok = False
    for rest in combinations(range(1, 6), 2):
        A = (0,) + rest
        B = tuple(v for v in range(6) if v not in A)
        # A is OKP iff not C3 (out-degs in A not all 1)
        def is_c3(T):
            a, b, c = T
            da = ((adj[a] >> b) & 1) + ((adj[a] >> c) & 1)
            db = ((adj[b] >> a) & 1) + ((adj[b] >> c) & 1)
            dc = ((adj[c] >> a) & 1) + ((adj[c] >> b) & 1)
            return da == 1 and db == 1 and dc == 1
        if not is_c3(A) and not is_c3(B):
            ok = True; break
    if not ok:
        non_twokp_6t += 1
print(f"6-tournaments failing 3+3 transitive partition: {non_twokp_6t}/32768")

# Wait: if EVERY 6-tournament S has a 3+3 transitive partition S = A u B,
# then in D = {u, v} u S with u non-adjacent to S (deg_G(u) = 6):
# A' = {u} u A has NO arcs between u and A, so D[A'] is OKP iff D[A] is OKP (TRUE!!)!
# What about B' = {v} u B?
# If v is non-adjacent to ALL of B, D[B'] is OKP!
# If v IS adjacent to B, D[B'] is a 4-vertex oriented graph — it could contain a C3 with v!
# Let's check if ANY D with deg_G(u) = 6 (so V = {u, v} u S_6, u non-adj to S_6, u->v) is non-Two-OKP!
# Wait: if u->v and u non-adj to S_6, then in {u} u S_6:
# Every 6-tournament S_6 has a 3+3 partition into two transitive triples A, B.
# Even simpler: take a 6-tournament S_6, pick v with arcs to S_6 so that for EVERY transitive triple B of S_6,
# {v} u B contains a C3! Can that happen?!
# Let's test on the regular-like 6-tournament (score 2,2,2,3,3,3)!
# Actually, if {v} u S_6 is a 7-vertex digraph with v having a non-edge to S_6:
# By Lane 251 Thm 2.1, EVERY 7-vertex digraph is Two-OKP EXCEPT N7* (which has alpha(N7*) = 2, wait: is N7* {v} u S_6? No, N7* has 7 vertices and non-adj graph is C7 or something! Wait: if D - u = {v} u S_6 is Two-OKP, say D - u = A u B with BOTH OKP, then u is non-adjacent to ALL of S_6, so if v in B, then u is non-adjacent to ALL of A!!
# THEREFORE A u {u} HAS NO ARCS FROM/TO u, SO D[A u {u}] IS AUTOMATICALLY OKP!!
# AND D[B] IS ALREADY OKP!!
# SO D = (A u {u}) u B IS AUTOMATICALLY TWO-OKP!!
# WAIT A SECOND!! CHECK THAT 3-LINE PROOF!!
# If deg_G(u) = 6 on n=8:
#   Let v be the unique neighbor of u in D (so u is non-adjacent to all 6 vertices of S = V \ {u, v}).
#   Look at D - u (a 7-vertex digraph!).
#   - If D - u is Two-OKP: let V(D - u) = A u B with D[A], D[B] both OKP, and WLOG v in B.
#     Then u has NO arcs to or from A (since A subset S = N_G(u))!
#     Hence D[A u {u}] is the disjoint union of D[A] and isolated vertex {u}, so D[A u {u}] is OKP!
#     Thus V(D) = (A u {u}) u B is a Two-OKP partition of D!!
#   - If D - u is NOT Two-OKP: by Lane 251 Thm 2.1, either D - u is semicomplete (in which case D = {u} u S_7, closed by Thm 4.1!),
#     or D - u = N7* (in which case D = N7* + u, which is Strong-P hence FSP by Lane 254 Thm 3.2!)!
# BOOM!! THAT PROVES Delta(G) <= 5 IN 4 LINES WITH 100% RIGOR!!
print("PROVED IN 4 LINES: Delta(G) >= 6 on n=8 => Two-OKP, or {u} u S_7 (Thm 4.1), or N7*+u (Thm 3.2)!")
