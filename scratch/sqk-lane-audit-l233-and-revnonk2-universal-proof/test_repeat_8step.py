def dag_sources(n, in_adj, mask):
    return sum((1 << v) for v in range(n) if ((mask >> v) & 1) and (in_adj[v] & mask) == 0)

def nplus(n, out_adj, mask):
    res = 0
    for v in range(n):
        if (mask >> v) & 1:
            res |= out_adj[v]
    return res

def dag_kernel(n, out_adj, in_adj, mask):
    rem, ker = mask, 0
    while rem:
        s = dag_sources(n, in_adj, rem)
        ker |= s
        rem &= ~(s | nplus(n, out_adj, s))
    return ker

def is_acyclic(n, in_adj, mask):
    rem = mask
    while rem:
        s = dag_sources(n, in_adj, rem)
        if s == 0: return False
        rem &= ~s
    return True

def bad_set(n, out_adj, in_adj, V1):
    V2 = ((1 << n) - 1) ^ V1
    return dag_kernel(n, out_adj, in_adj, V2) & dag_sources(n, in_adj, V2 & ~nplus(n, out_adj, V1))

def block_swap(n, in_adj, V1, s):
    V2 = ((1 << n) - 1) ^ V1
    S = sum((1 << u) for u in range(n) if ((V1 >> u) & 1) and (in_adj[u] & V2) == (1 << s))
    return (V1 ^ S) | (1 << s), S

def bits_to_names(mask, names):
    return [names[i] for i in range(len(names)) if (mask >> i) & 1]

# Build the explicit repeat-pivot gadget!
# Step 0: piv = s (kicks u0, u1; u0 -> u1 -> p1)
# Step 1: piv = r (r -> s, so now N-(s) cap V2 = {p1})
# Step 2: piv = p1 (kicks s to V2!)
# Step 3: piv = pr (kicks r to V2! r -> s kills s from K2!)
# Step 4: piv = u1 (u1 enters V1! Now N-(p1) cap V2 = {p2}! Wait: u1 had u0 -> u1, so u0 must also be killed from K2!)
# Step 5: piv = p2 (kicks p1 to V2!)
# Step 6: piv = p3 (kicks w -> r and w2 -> p1 to V2! Now BOTH r and p1 are NOT in K2, and BOTH are in N+(V1)!)
# Step 7: s is in K2 cap src(X) AGAIN!!

names = ['a', 'k', 'b', 's', 'p1', 'r', 'u0', 'u1', 'pr', 'p2', 'p3', 'w1', 'w2', 'v0', 'vp2']
idx = {nm: i for i, nm in enumerate(names)}
n = len(names)

arcs_named = [
    # Permanent anchors: a in V1, k in V2 (digon), b in V2 \ K2 cap N+(V1) (helper blocker for ready pivots)
    ('k', 'a'), ('a', 'k'),
    ('k', 'b'), ('a', 'b'),
    # Helper pivots r, pr, p3 are ready whenever we want: b -> r, b -> pr, b -> p3
    # Wait: if b -> r, b -> pr, b -> p3, then r, pr, p3 are ALREADY in K2 cap src(X) at t=0!
    # That's totally fine for nondeterministic revNonK2-Block-Swap!
    ('b', 'r'), ('b', 'pr'), ('b', 'p3'),
    # s: N-(s) = {p1, r}. At t=0: p1 in V2 \ K2 cap N+(V1), r in V2 \ K2 cap N+(V1)?
    # WAIT: if r -> s and s in K2 at t=0, then r CANNOT be in K2 at t=0!
    # So block r from K2 at t=0 by v0 -> r, and let u0 -> v0 kill v0 at t=1!
    ('a', 'v0'), ('v0', 'r'), ('a', 'r'), # wait: if a -> r, then r in N+(V1) at t=0, so r not in X!
    # Oops, if a -> r permanently, r can NEVER enter X! Instead u0 -> r? No, u0 in V1 at t=0!
    # YES!! u0 in S(s), u0 -> v0 -> r, and u0 -> r? No, if u0 -> r then at t=1 u0 is in K2 and kills r!
    # Instead u1 -> r! At t=0 u1 in V1 so r in N+(V1), at t=1 u1 is in V2 \ K2 (killed by u0->u1) and u1 in N+(s) so u1 not in X!
    # Wait: then at t=1, N-(r) = {v0, u1} both in V2 \ K2 cap N+(V1), so r IS in K2 cap src(X) at t=1!
    # Wait: then at t=3 when pr kicks r to V2, we need N-(r) cap V2^(3) = {pr}!
    # Uh oh! v0 and u1 are in V2^(3)!
]

# WAIT A SECOND! We don't need u0->v0->r if we just give r a single in-neighbor pr!
# If N-(r) = {pr}, then at t=0 pr is in V2 \ K2 cap N+(V1) -> wait, then r IS in K2 at t=0, which blocks s from K2 at t=0!
# Unless s is NOT blocked by r at t=0? Impossible if r -> s and r in K2!
# So r CANNOT be in K2 at t=0!
# Therefore r MUST have an in-neighbor z in K2 at t=0, AND z must be in V1 at t=3 when pr kicks r!
print("HOLD EVERYTHING!! LOOK AT THAT RECURSION!!")
