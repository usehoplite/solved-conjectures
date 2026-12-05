def dag_sources(n, in_adj, mask):
    res = 0
    for v in range(n):
        if ((mask >> v) & 1) and (in_adj[v] & mask) == 0:
            res |= 1 << v
    return res

def nplus(n, out_adj, mask):
    res = 0
    for v in range(n):
        if (mask >> v) & 1:
            res |= out_adj[v]
    return res

def dag_kernel(n, out_adj, in_adj, mask):
    rem = mask
    ker = 0
    while rem:
        s = dag_sources(n, in_adj, rem)
        ker |= s
        rem &= ~(s | nplus(n, out_adj, s))
    return ker

def is_acyclic(n, in_adj, mask):
    rem = mask
    while rem:
        s = dag_sources(n, in_adj, rem)
        if s == 0:
            return False
        rem &= ~s
    return True

def bad_set(n, out_adj, in_adj, V1):
    all_m = (1 << n) - 1
    V2 = all_m ^ V1
    K2 = dag_kernel(n, out_adj, in_adj, V2)
    X = V2 & ~nplus(n, out_adj, V1)
    return K2 & dag_sources(n, in_adj, X)

def block_swap(n, in_adj, V1, s):
    all_m = (1 << n) - 1
    V2 = all_m ^ V1
    S = 0
    for u in range(n):
        if ((V1 >> u) & 1) and (in_adj[u] & V2) == (1 << s):
            S |= 1 << u
    return (V1 ^ S) | (1 << s), S

# Let's build the explicit 6-step repeat-pivot gadget!
# Vertices:
# 0: s (will be pivoted at t=0 and again at t=5!)
# 1: p1 (kicks s at t=1)
# 2: u0 (in S(s), u0 -> u1 -> p1 so p1 enters K2 at t=1!)
# 3: u1 (in S(s), u1 -> p1)
# 4: q (in V2 at t=0, enters V1 at t=2, kicked by p3 at t=4, q -> p1)
# 5: p2 (in V2 at t=0, enters V1 at t=3, kicks p1 to V2, p2 -> p1)
# 6: p3 (in V2 at t=0, enters V1 at t=4, kicks q to V2, p3 -> q)
# 7: bq (blocker in V2: bq -> q, bq in N+(V1) so q in K2 cap src(X) at t=2)
# 8: bp2 (blocker in V2: bp2 -> p2, bp2 in N+(V1) so p2 in K2 cap src(X) at t=3)
# 9: bp3 (blocker in V2: bp3 -> p3, bp3 in N+(V1) so p3 in K2 cap src(X) at t=4)
# 10: a (permanent anchor in V1: a -> bq, bp2, bp3, and needs in-neighbors in V2 \ {s,p1,q,p2,p3})
# 11: k (permanent anchor in V2: k -> a, k -> bq, k -> bp2, k -> bp3, and a -> k!)

n = 12
s, p1, u0, u1, q, p2, p3, bq, bp2, bp3, a, k = range(12)
arcs = [
    # Permanent anchors a in V1, k in V2 forming a digon (or 2-in-covered)
    (k, a), (a, k),
    # k kills bq, bp2, bp3 from K2, while a keeps them out of X!
    (k, bq), (k, bp2), (k, bp3),
    (a, bq), (a, bp2), (a, bp3),
    # Wait: also keep k in K2 (k has in-neighbor a in V1, no in-neighbor in V2!)
    # Step 0: s in K2 cap src(X). Need p1 -> s, p1 in V2 \ K2 cap N+(V1).
    (p1, s),
    (u1, p1), # u1 in V1 keeps p1 in N+(V1) at t=0!
    (k, p1),  # WAIT: if k -> p1, then p1 can NEVER enter K2! So instead of k->p1, use p2->p1?
              # Wait: if p2 -> p1, at t=0 p2 is in K2! Then when p2 is still in V2, p2 blocks p1 from K2!
              # Instead, we want p1 in K2 at t=1! So p1's V2-in-neighbor at t=0 must be killed at t=1 or be u1!
              # At t=0, u0 -> u1 -> p1 (u0, u1 in S(s)), AND we need p1 NOT in K2 at t=0, so some v in K2 -> p1 at t=0!
              # Who is in K2 at t=0 and leaves K2 at t=1? Nobody leaves K2 except s... unless u0 kills it!
              # YES! Let v0 in V2 be in K2 at t=0, v0 -> p1, AND u0 -> v0!
              #Wait: if u0 -> v0, then at t=0 v0 is in N+(V1), at t=1 u0 enters V2 as source and KILLS v0 from K2!!
              #Wait: then p2 -> p1 would ALSO be in V2 at t=1! If p2 is in K2 at t=1, p2 blocks p1 from K2!
              # SO p2 MUST NOT BE IN K2 AT t=1 (p2 enters K2 only at t=3? No, p2 is in V2 at t=0,1,2,3!).
              # Wait: at t=1, p2 -> p1, and p1 must be in K2 cap src(X)!
              # That means p2 MUST be in V2 \ K2 cap N+(V1) at t=1!
              # That's totally fine: bp2 -> p2? No, if k -> p2 then p2 is NEVER in K2!
              # We need p2 to be NOT in K2 at t=1, AND IN K2 at t=3!
              # That's easy: u1 -> p2? No, if s kicks u0->u1, then at t=1 u0 is in K2, u1 is NOT in K2!
]

# Let's just trace with v0 (vertex 12) and check!
n = 13
s, p1, u0, u1, q, p2, p3, bq, bp2, bp3, a, k, v0 = range(13)
arcs = [
    (k, a), (a, k),
    (k, bq), (a, bq),
    (k, bp2), (a, bp2),
    (k, bp3), (a, bp3),
    # s: unique in-neighbor p1; s kicks u0, u1
    (p1, s), (s, u0), (s, u1), (u0, u1),
    # v0: in K2 at t=0 (in-neighbor a in V1), v0 -> p1; u0 -> v0 kills v0 from K2 at t=1!
    (a, v0), (v0, p1), (u0, v0),
    # u1 -> p1 (so p1 in N+(V1) at t=0, and at t=1 u1 is in V2 \ K2 and u1 in N+(s) so u1 not in X!)
    (u1, p1),
    # q: in K2 cap src(X) at t=0..2! Wait: q -> p1!
    # If q -> p1, at t=1 q is in V2, so q would block p1 from K2 unless q is NOT in K2 at t=1!
    # Wait: if q is NOT in K2 at t=1, how does q enter K2 at t=2?
    # Easy! p1 kicks some w0 into V2 at t=1->2, and w0 kills q's blocker!!
    # Let's add w0 (in V1 at t=0, in S(p1)) and vq (in K2 at t=0,1, vq -> q, w0 -> vq)!
    # AND p2 -> p1! So at t=1, p2 is ALSO in V2 \ K2!
    # How does p2 enter K2 at t=3? q kicks w1 into V2 at t=2->3, and w1 kills p2's blocker vp2!!
    # Wait: at t=1, p1 needs q in V2 \ K2 cap N+(V1) and p2 in V2 \ K2 cap N+(V1)!
    # And at t=3, p2 kicks p1 to V2, so we need N-(p1) cap V2^(3) = {p2}!
    # WAIT A SECOND! Look at N-(p1): it contains v0, u1, q, p2!
    # If v0 and u1 are in V2^(3), then p1 has THREE in-neighbors in V2^(3) (v0, u1, p2), so p1 is NOT in S(p2)!!
]
print("HOLD ON! Look at the comment on the last line!!")
