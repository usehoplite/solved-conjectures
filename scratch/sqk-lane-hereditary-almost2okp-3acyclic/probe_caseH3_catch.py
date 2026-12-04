from probe_sf import ok_acyclic, two_set_2okp, is_qk, peel_sf

# W14_caseH3_xswap: n=14 (even, half=7), |S_H|=2 <= 1+1[n even], |S_0|=0, sink-free, oriented!
# x=0
# I_H = {a1=1, a2=3}, N^+_H(I_H) = {b1=2, b2=4}, S_iso(H) \ S_0 = {d=5}
# R_sf(H) = {h=6, w=7} u L={8,9,10,11,12,13} (size 8): h -> L -> w -> h, and w -> x!
n = 14
adj = [set() for _ in range(n)]
x, a1, b1, a2, b2, d, h, w = 0, 1, 2, 3, 4, 5, 6, 7
L = list(range(8, 14))
adj[x].update([a1, a2])
adj[a1].add(b1); adj[b1].add(d); adj[d].add(b2)
adj[a2].add(b2); adj[b2].add(h)
for u in L:
    adj[h].add(u)
    adj[u].add(w)
adj[w].update([h, x])

H = set(range(n)) - {x}
# 2-OKP partition of H: A1 = {a1, a2, d, h}, A2 = {b1, b2, w} u L
A1 = {a1, a2, d, h}
A2 = {b1, b2, w} | set(L)
assert A1 | A2 == H and not (A1 & A2)
assert ok_acyclic(n, adj, A1) is not None
assert ok_acyclic(n, adj, A2) is not None
assert all(len(adj[u]) > 0 for u in range(n))
indeg = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
assert all(dd > 0 for dd in indeg)

Ih, Sh, Rsh = peel_sf(n, adj, H)
r1I = Ih | set().union(*(adj[u] for u in Ih))
r2I = r1I | set().union(*(adj[u] for u in r1I))
S0 = Sh - r2I
print(f"n={n}, half={n//2}, S_H={sorted(u for u in H if sum(1 for v in H if u in adj[v])==0)}")
print(f"Ih={sorted(Ih)}, Sh={sorted(Sh)}, S0={sorted(S0)}, Rsh={sorted(Rsh)}")
for sw, (p1, p2) in enumerate([(A1, A2), (A2, A1)]):
    Q1, Q2 = two_set_2okp(n, adj, Rsh, p1, p2)
    print(f"Order {sw}: Q1={sorted(Q1)} (|Q1|={len(Q1)}), Q2={sorted(Q2)} (|Q2|={len(Q2)})")
    for idx, Q in enumerate([Q1, Q2], 1):
        B = Ih | Q
        K1 = B | S0
        Kswap = (B - adj[x]) | {x}
        print(f"  Q{idx}: is_qk(B|S0)={is_qk(n, adj, K1)} (|K|={len(K1)}), is_qk(x-swap)={is_qk(n, adj, Kswap)} (|K|={len(Kswap)})")
        # Check which vertices Kswap misses
        r1 = Kswap | set().union(*(adj[u] for u in Kswap))
        r2 = r1 | set().union(*(adj[u] for u in r1))
        print(f"       x-swap misses: {sorted(set(range(n)) - r2)}")
