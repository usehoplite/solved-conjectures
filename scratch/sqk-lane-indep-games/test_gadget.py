from fractions import Fraction
import random

def closed_out(out, S):
    r = set(S)
    for u in S:
        r |= out[u]
    return r

def two_out(out, S):
    return closed_out(out, closed_out(out, S))

def all_indep(n, adj):
    res = []
    def dfs(i, cur, forb):
        if cur:
            res.append(frozenset(cur))
        for v in range(i, n):
            if not ((forb >> v) & 1):
                dfs(v + 1, cur + [v], forb | adj[v] | (1 << v))
    dfs(0, [], 0)
    return res

def test_digraph(name, n, arcs):
    out = [set() for _ in range(n)]
    adj_mask = [0] * n
    for u, v in arcs:
        if u == v: continue
        out[u].add(v)
        adj_mask[u] |= (1 << v)
        adj_mask[v] |= (1 << u)

    indep = all_indep(n, adj_mask)
    qks = [S for S in indep if len(two_out(out, S)) == n]
    mis_qks = [S for S in qks if all(not (S < T) for T in indep)]
    print(f"=== {name} (n={n}, |I*|={len(indep)}, |Q|={len(qks)}, |MIS_Q|={len(mis_qks)}) ===")
    return out, indep, qks, mis_qks

# Let's construct a gadget where Q_1={a1,b1}, Q_2={a2,b2}, Q_3={a3,b3} form a 3-cycle,
# v -> a1,a2,a3, v non-adj to b1,b2,b3, b1->b2->b3->b1,
# and Q_hit = {u} covers v, b1, b2, b3, a1, a2, a3? No, if u covers Q_i then u beats Q_i.
# Wait: what if we have TWO hit vertices u1, u2?
# Suppose u1 -> v, b1, b2, b3; u1 -> u2? Wait: what if Q_hit1 = {u1}, Q_hit2 = {u2},
# and we have a 5-cycle or tournament among {Q_hit, Q_1, Q_2, Q_3}?
# Let's check with exact rational / simplex check on our C++ solver by testing 1000 structured gadget graphs!

# First check: can a SINGLE Q_hit = {u} + Q1, Q2, Q3 work if u -> Q1, Q2, Q3? No, then u is a dominant strategy (p(u)=1, cov(v)=1).
# So Q_hit MUST LOSE to some Q_i, OR tie with all Q_i!
# Wait: to tie with Q_i = {a_i, b_i}, we need:
#   NOT (Q_i <= N+[Q_hit]) AND NOT (Q_hit <= N+[Q_i]).
# Notice: if Q_hit = {u} is a SINGLETON, then NOT (u in N+[Q_i]) means neither a_i->u nor b_i->u.
# If ALSO NOT (Q_i <= N+[u]), then either u not-> a_i or u not-> b_i.
# Since we WANT u -> b_i (so {u} covers {v, b_i}), we need u NOT-> a_i AND a_i NOT-> u!
# That means u and a_i are NON-ADJACENT!
# What happens if u is non-adjacent to a_1, a_2, a_3?!
# Then {u, a_i} is an independent set, and N+[{u, a_i}] contains {u, v, b_1, b_2, b_3, a_i, a_{i+1}}!
# So {u, a_i} covers Q_i AND Q_{i+1}, AND {u, a_i} beats {u}!
# Wait: if {u} is NOT a MIS (because {u, a_i} > {u}), then in MIS_QK(D), {u} is NOT EVEN IN THE GAME!
# Instead {u, a_1}, {u, a_2}, {u, a_3} are in the game, and they ALL cover v!
#
# NOW WHAT IF Q_hit = {u1, u2} has size 2?!
# We want:
#   - u1 -> v, b1, b2, b3 (so Q_hit covers {v, b_k} for all k!)
#   - a_i -> u1 (so u1 IS adjacent to a_i, no {u1, a_i}!)
#   - u2 -> a1, a2, a3? NO, then Q_hit covers Q_i!
#   - Instead: u2 NOT-> a_i AND a_i NOT-> u2? No, then {u2, a_i} is independent.
#   - WAIT: what if b_i -> u2 and u2 -> a_i? No, then Q_hit covers {a_i, b_i} (since u1->b_i and u2->a_i)!
#   - WAIT: what if a_i -> u1, b_i -> u1, AND u2 is beaten by NOTHING in Q_i (so u2 -> a_i, b_i)? Still Q_hit covers Q_i!
#   - OH!! Look at the 2x2 matrix between {u1, u2} and {a_i, b_i} when ALL 4 pairs are adjacent:
#     For Q_hit = {u1, u2} NOT to cover Q_i = {a_i, b_i}:
#       Either a_i not in N+[u1, u2] (so a_i -> u1 AND a_i -> u2! Then Q_i COVERS Q_hit!!)
#       OR b_i not in N+[u1, u2] (so b_i -> u1 AND b_i -> u2! Then Q_i COVERS Q_hit!!)
#
# WHOA!! STOP EVERYTHING!! READ THAT AGAIN!!
# If every vertex of Q_hit is ADJACENT to every vertex of Q_i (no non-edges between them),
# then EITHER Q_hit <= N+[Q_i] OR Q_i <= N+[Q_hit]!!
# PROOF: If Q_i is NOT <= N+[Q_hit], pick x in Q_i \ N+[Q_hit]. Since x is adjacent to every y in Q_hit
# and no y in Q_hit beats x, x MUST beat EVERY y in Q_hit! Hence Q_hit <= N+[x] <= N+[Q_i]!!
print("Key observation verified in comments: complete bipartite adjacency between I and J forces I <= N+[J] or J <= N+[I]!")
