from itertools import combinations, permutations
from fractions import Fraction
import random

# 1. Audit Lane 261 Thm 4.2:
# (a) I_3 u {x,y} OKP Lemma: Any 5v digraph D = I_3 u {x,y} (I_3 independent of size 3)
#     is OKP? Wait: if {x, y} has an arc x->y and I_3 has arcs forming an oriented C_3 with x,y?
#     Wait: I_3 is independent! So any 3-vertex subset of I_3 u {x,y} has at most 2 vertices from {x,y}
#     and at least 1 from I_3, OR 2 from I_3 (so has a non-edge -> CANNOT be an oriented C_3!).
#     Wait: a 3-subset with 2 from {x,y} and 1 from I_3 CAN be an oriented C_3 (x->y->z->x)!
#     So I_3 u {x,y} is NOT always OKP!
#     WAIT: what IS the I_3 u {x,y} OKP Lemma in Lane 261?!
#     If D on 8 vertices has an independent set I_3 of size 3, then V = I_3 u C_5!
#     If C_5 = V \ I_3 is NOT semicomplete, then C_5 has a non-adjacent pair {x, y}!
#     Then V = (I_3 u {x, y}) u (C_5 \ {x, y}) is a 5+3 partition!
#     Wait: if {x, y} is non-adjacent, then I_3 u {x, y} is BIPARTITE (parts I_3 and {x, y})!
#     AND EVERY BIPARTITE DIGRAPH IS OUT-KERNEL-PERFECT (Richardson's Theorem: no odd directed cycles)!!
#     WHOA!! OF COURSE!!
#     If x and y are NON-ADJACENT, then I_3 u {x, y} is a BIPARTITE digraph (parts I_3 and {x, y}),
#     hence has NO odd directed cycles, hence is OKP by Richardson's Theorem!!
#     And the remaining 3 vertices R = C_5 \ {x, y} are OKP iff D[R] is NOT an oriented directed C_3!
#     So D is Two-OKP UNLESS for EVERY non-adjacent pair {x, y} in C_5, D[C_5 \ {x, y}] IS an oriented C_3!
#     Let's check which 5-vertex digraphs C_5 have the property that for EVERY non-edge {x,y} in C_5,
#     D[C_5 \ {x,y}] is an oriented C_3 (and also no 4+4 Two-OKP partition with I_3)!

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

def is_ori_c3(adj, verts):
    a, b, c = verts
    # no digons, directed 3-cycle
    for u, v in [(a,b), (b,c), (a,c)]:
        if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
            return False
        if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
            return False
    return not has_ok(adj, verts)

# Check ALL 5-tournaments (up to isomorphism) for whether C_5 is OKP or has an OKP-free 4-subset, etc.!
# Wait: if C_5 has a non-edge {x, y}, then for D = I_3 u C_5 to be non-Two-OKP:
# 1) D[C_5 \ {x, y}] MUST be an oriented C_3 (for EVERY non-edge {x, y} of C_5!).
# 2) Also, for EVERY vertex z in C_5, I_3 u {z} is bipartite (hence OKP!), so D[C_5 \ {z}] MUST be non-OKP!
# Let's check: can a NON-semicomplete 5-vertex digraph C_5 satisfy (1) AND (2)?!
# Suppose {x, y} is a non-edge of C_5. Then R = C_5 \ {x, y} = {a, b, c} is an oriented C_3!
# Now pick z = a in R! Then C_5 \ {a} = {b, c, x, y} MUST be non-OKP!
# Since {x, y} is a non-edge, {b, c, x, y} CANNOT be K_4^* (which is semicomplete!).
# So {b, c, x, y} MUST contain an oriented C_3! Since {x, y} is a non-edge, that C_3 must be {b, c, x} or {b, c, y}!
# Wait: let's check ALL 5-vertex digraphs with at least 1 non-edge where:
# - every non-edge's complement is an oriented C_3, AND
# - every 4-vertex induced subgraph is non-OKP!
# Since R = {a, b, c} is an oriented C_3 (say a->b->c->a), there are only 2*3 = 6 pairs between {x,y} and {a,b,c},
# each with 4 states (none, ->, <-, <->), so 4^6 = 4096 total cases! We can check ALL 4096 exhaustively in 0.1s!

surv_nonsemi_c5 = 0
for bits in range(1 << 12):
    # vertices: 0,1,2 = a,b,c (0->1->2->0), 3,4 = x,y (non-adjacent)
    adj = [0] * 5
    adj[0] |= (1 << 1); adj[1] |= (1 << 2); adj[2] |= (1 << 0)
    idx = 0
    for u in [3, 4]:
        for v in [0, 1, 2]:
            if (bits >> idx) & 1: adj[u] |= (1 << v)
            idx += 1
            if (bits >> idx) & 1: adj[v] |= (1 << u)
            idx += 1
    # Condition 1: for EVERY non-adjacent pair {u, v}, complement is ori C_3
    cond1 = True
    for u, v in combinations(range(5), 2):
        if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
            rest = [w for w in range(5) if w not in (u, v)]
            if not is_ori_c3(adj, rest):
                cond1 = False; break
    if not cond1: continue
    # Condition 2: every 4-vertex induced subgraph is non-OKP
    cond2 = all(not is_okp(adj, [w for w in range(5) if w != z]) for z in range(5))
    if cond2:
        surv_nonsemi_c5 += 1

print(f"Non-semicomplete 5v cores C_5 surviving I_3 u {{x,y}} + I_3 u {{z}} checks: {surv_nonsemi_c5}/4096")

# Now check ALL 5-tournaments (2^10 = 1024) for Condition 2 (every 4-vertex induced subgraph is non-OKP)!
def canon_digraph(n, adj):
    best = None
    for p in permutations(range(n)):
        bits = 0; idx = 0
        for i in range(n):
            for j in range(n):
                if i != j:
                    if (adj[p[i]] >> p[j]) & 1: bits |= (1 << idx)
                    idx += 1
        if best is None or bits < best: best = bits
    return best

surv_5t = {}
for bits in range(1 << 10):
    adj = [0] * 5
    idx = 0
    for u in range(5):
        for v in range(u + 1, 5):
            if (bits >> idx) & 1: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
            idx += 1
    if all(not is_okp(adj, [w for w in range(5) if w != z]) for z in range(5)):
        c = canon_digraph(5, adj)
        if c not in surv_5t:
            surv_5t[c] = (adj, sorted([bin(a).count('1') for a in adj]))
print(f"Surviving 5-tournaments where every 4-subset is non-OKP: {len(surv_5t)}")
for c, (adj, degs) in surv_5t.items():
    print(f"  out-degs={degs}, adj={adj}")

# WAIT: what about semicomplete 5v digraphs WITH digons?
# Every 4-subset non-OKP is EVEN HARDER with digons (since digons help OKP), and even if any survived,
# Theorem 4.1 applies to ALL semicomplete S_5 (with arbitrary digons!) anyway!!
# Let's also check alpha(D) >= 4 on n=8:
# If I_4 is an independent set of size 4, then D[I_4] is edgeless (OKP!), and V \ I_4 has size 4:
# Wait: if D[V \ I_4] is non-OKP, can D = I_4 u H_4 be non-Two-OKP?
# Pick ANY x in H_4! Then I_4 u {x} is BIPARTITE (parts I_4 and {x}), hence OKP!
# So for D to be non-Two-OKP, H_4 \ {x} MUST be an oriented C_3 for EVERY x in H_4!
# Can a 4-vertex digraph H_4 have ALL FOUR 3-vertex induced subgraphs be oriented C_3's?!
# NO!! In a 4-tournament, the sum of out-degrees is 6, so at least one vertex has out-degree 0 or 3,
# OR the score sequence is (1,1,2,2) which has at most TWO C_3's (never 4, because every C_3 has score (1,1,1),
# and 4 C_3's would need every vertex to have out-degree 1 in 3 subgraphs, impossible in a 4-tournament)!
four_c3_count = 0
for bits in range(1 << 6):
    adj = [0] * 4; idx = 0
    for u in range(4):
        for v in range(u + 1, 4):
            if (bits >> idx) & 1: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
            idx += 1
    if all(is_ori_c3(adj, [w for w in range(4) if w != z]) for z in range(4)):
        four_c3_count += 1
print(f"4-tournaments with all four 3-subsets being ori C_3: {four_c3_count}/64 (proves alpha>=4 => Two-OKP!)")
