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

names = ['a', 'k', 'b', 's', 'p1', 'p2', 'q1', 'u0', 'u1', 'z', 'q2', 'w0', 'q3', 'w1', 'd', 'q4', 'w2', 'q5', 'w3']
idx = {nm: i for i, nm in enumerate(names)}
n = len(names)

arcs_named = [
    ('k', 'a'), ('a', 'k'),
    ('k', 'b'), ('a', 'b'),
    ('b', 'q2'), ('b', 'q4'), ('b', 'q5'),
    ('p1', 's'),
    # q1: N-(q1) = {q4}. At t=0..1 q4 is in V2 \ K2 cap N+(V1)?
    # Wait: if q4 in K2 at t=0, q4 blocks q1! So let d -> q4 and w0 -> d? No, use w2 -> q4!
    # Simpler: q1 has N-(q1) = {q4}, q4 blocked from K2 by u0 -> q4 (at t=1 u0 enters K2, at t=3 w0 kills u0 -> q4 enters K2!)
    # Wait: at t=0, u0 is in V1, so u0 -> q4 keeps q4 in N+(V1)! And we need q4 NOT in K2 at t=0 so q1 IS in K2 at t=1!
    # Give q4 in-neighbor k? No, then q4 NEVER enters K2! Give q4 in-neighbor d? At t=0 d is in V1.
    # Give q4 in-neighbor vq4? Even simpler: let q1 have N-(q1) = {q4}, and at t=0 q4 is ALREADY in V2 \ K2?
    # Wait: at t=1 q1 pivots, so q4 is NOT in K2 at t=1 (killed by u0->q4? No, u0 is STILL in V1 at t=1 until q1 kicks it!).
    # So just kick q4's blocker at t=3! Let q2 kick w0 -> u0 AND w0 -> vq4 (where vq4 -> q4, a -> vq4)!
    # Better: just use a tiny clean vertex list!
    ('q1', 'u0'), ('q1', 'u1'), ('u0', 'u1'), ('u0', 'z'),
    ('u1', 'p1'), ('z', 'p1'), ('p2', 'p1'),
    ('b', 'z'),
    ('u0', 'p2'), ('b', 'p2'),
    ('q2', 'w0'), ('w0', 'u0'),
    ('u0', 'w1'), ('q3', 'w1'), ('w1', 'p1'), ('b', 'w1'),
    ('a', 'u0'),
    ('q2', 'd'), ('w0', 'd'), ('a', 'd'), ('d', 'z'), ('d', 'p2'), ('d', 'w1'),
    # Kick q1 at t=4 via q4, then kill q1 from K2 via q5 kicking w2 -> q1!
    #Wait: q4 -> q1, and q4 blocked from K2 at t=0..2 by w3 (wait, w3 in V2? Let's make vq4 in V2, a->vq4, vq4->q4, w0->vq4!)
    # Actually let's use w3 as vq4!
    ('q4', 'q1'), ('a', 'w3'), ('w3', 'q4'), ('w0', 'w3'), ('d', 'q4'),
    # q5 kicks w2 -> q1 (kills q1 from K2 so u1 can pivot!) AND w2 -> q3's blocker?
    # Wait: q3 must NOT be in K2 at t=5 (so w1 can pivot!), and MUST be in K2 at t=8!
    # Put d -> q3 and w3 -> q3? Wait: if w0 kills w3 at t=3, then q3 enters K2 at t=3 (too early!).
    # Instead, let q5 kick w2 -> q1 (and w2 -> vq3? We can just put w2 -> q3? No, w2 kills q3!).
    # Let q3 be blocked by q1 -> q3! Wait: at t=5 q1 enters V2 as a source (q1 in K2), so q1 -> q3 blocks q3 at t=5!
    # Then at t=6 q5 kicks w2 -> q1, killing q1 from K2, which unblocks BOTH u1 AND q3!!
    # Wait: we need w1 to pivot BEFORE q3 enters K2! So pivot w1 at t=5 (while q1 is in K2 blocking q3!),
    # THEN pivot q5 at t=6 (kicking w2 -> q1), THEN pivot u1 at t=7, THEN pivot p2 at t=8 (kicking p1 to V2),
    # THEN pivot q3 at t=9 (kicking w1 to V2, killing p1 from K2)!!
    # THEN s PIVOTS A SECOND TIME AT t=10!!
    ('q1', 'q3'), ('q5', 'w2'), ('w2', 'q1'), ('b', 'q3'), ('d', 'q3'),
    # Wait: at t=0..4, q1 is in V2 (t=0..1) and V1 (t=2..4), so q1 -> q3 keeps q3 in N+(V1) at t=2..4 and blocked at t=5!
    # At t=0..1, q1 is in K2, so q1 -> q3 blocks q3 from K2 at t=0..1!
    # At t=5, q1 is in V2 and in K2, so q1 -> q3 blocks q3 from K2 at t=5!
    # At t=6, q5 kicks w2 -> q1, so q1 leaves K2 (and q4 in V1 -> q1 not in X), so q3 enters K2 cap src(X)!!
    # Wait: w1 needs N-(w1) cap V2^(9) = {q3}!
    # Currently N-(w1) = {u0, q3, b, d}. Uh oh! u0, b, d are in V2^(9)!
    # Fix: ONLY q3 -> w1! (Remove u0->w1, b->w1, d->w1!)
    # Wait: if N-(w1) = {q3} ONLY, then at t=0..5 q3 is in V2 \ K2 cap N+(V1)?
    # At t=0..1 q3 is in N+(d) <= N+(V1), at t=2..4 q3 is in N+(q1) <= N+(V1), at t=5 q3 is in V2 \ K2 AND q4->q1?
    # At t=5, q3 needs to be in N+(V1) so w1 is in src(X) at t=5! Just add z -> q3 (z enters V1 at t=4)!!
]

out_adj = [0]*n; in_adj = [0]*n
for u, v in arcs_named:
    ui, vi = idx[u], idx[v]
    out_adj[ui] |= 1 << vi
    in_adj[vi] |= 1 << ui

V1 = sum(1 << idx[nm] for nm in ['a', 'u0', 'u1', 'w0', 'd'])
all_m = (1 << n) - 1
V2 = all_m ^ V1
print("SF:", all(in_adj[i] != 0 for i in range(n)))
print("V1 acyclic:", is_acyclic(n, in_adj, V1), "V2 acyclic:", is_acyclic(n, in_adj, V2))
print("CIC:", (V1 & ~nplus(n, out_adj, V2)) == 0)

seq = ['s', 'q1', 'p1', 'q2', 'z', 'u1', 'w1', 'p2', 'q3', 's']
for step, pname in enumerate(seq):
    B = bad_set(n, out_adj, in_adj, V1)
    print(f"t={step}: bad={bits_to_names(B, names)} | want={pname}")
    if not ((B >> idx[pname]) & 1):
        V2 = all_m ^ V1
        K2 = dag_kernel(n, out_adj, in_adj, V2)
        X = V2 & ~nplus(n, out_adj, V1)
        print(f"  FAILED! {pname} in V2={(V2>>idx[pname])&1}, in K2={(K2>>idx[pname])&1}, in X={(X>>idx[pname])&1}, in srcX={(dag_sources(n,in_adj,X)>>idx[pname])&1}")
        break
    V1, S = block_swap(n, in_adj, V1, idx[pname])
    print(f"  swapped {pname} -> kicked S={bits_to_names(S, names)}")
