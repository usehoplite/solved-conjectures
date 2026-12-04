from fractions import Fraction
from probe_known import analyze, is_qk_in, mcomp_qks, dpruned_mcomp, is_indep, exact_simplex_min_max, n1, in_mask

adj = [320, 192, 384, 65, 130, 260, 32, 8, 16]
n = 9
# Check oriented, source-free, sink-free, strongly connected, 3-colorable
for u in range(n):
    assert adj[u] != 0, f"sink {u}"
    assert in_mask(n, adj, u) != 0, f"source {u}"
    for v in range(u + 1, n):
        assert not (((adj[u] >> v) & 1) and ((adj[v] >> u) & 1)), f"digon {u},{v}"
full = (1 << n) - 1
for u in range(n):
    vis = 1 << u
    for _ in range(n): vis = n1(n, adj, vis)
    assert vis == full, f"not SC from {u}"
print("G9_FSQK_CE is oriented, source-free, sink-free, strongly connected, |A| =", sum(bin(x).count('1') for x in adj))
for u in range(n):
    outs = [v for v in range(n) if (adj[u] >> v) & 1]
    ins = [v for v in range(n) if (adj[v] >> u) & 1]
    print(f"  v={u}: out={outs}, in={ins}")
analyze("G9_FSQK_CE", n, adj)
