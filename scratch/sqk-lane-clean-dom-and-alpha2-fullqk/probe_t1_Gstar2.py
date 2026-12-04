import random

def test_graph(n, adj, name, num_orders=10):
    in_adj = [set() for _ in range(n)]
    digons = 0
    trans = 0
    for u in range(n):
        for w in adj[u]:
            in_adj[w].add(u)
            if u in adj[w]: digons += 1
        for w in adj[u]:
            if adj[u] & adj[w]: trans += 1
    digons //= 2
    d_in = [len(in_adj[u]) for u in range(n)]
    d_out = [len(adj[u]) for u in range(n)]
    if min(d_in) == 0 or min(d_out) == 0:
        return None
    e = 1 if n % 2 == 0 else 0
    min_margin = 10**9
    dom_fails = 0
    for v in range(n):
        rem0 = set(range(n)) - (adj[v] | {v})
        for trial in range(num_orders):
            rem = set(rem0)
            Q0, R0 = set(), set()
            while True:
                non_iso = [x for x in rem if not (in_adj[x] & rem) and (adj[x] & rem)]
                if not non_iso: break
                if trial == 0: q = min(non_iso)
                elif trial == 1: q = max(non_iso)
                else: q = random.choice(non_iso)
                Q0.add(q)
                out_q = adj[q] & rem
                R0 |= out_q
                rem -= ({q} | out_q)
            S_iso = {x for x in rem if not (in_adj[x] & rem)}
            I_cov = {s for s in S_iso if (in_adj[s] & R0)}
            S_un = S_iso - I_cov
            margin = len(S_un) - (len(adj[v]) + 2 + e + (len(R0) - len(Q0)) + len(I_cov))
            if margin < min_margin:
                min_margin = margin
            covered = set()
            for s in S_iso:
                covered |= adj[s]
            if adj[v].issubset(covered):
                dom_fails += 1
    print(f"{name}: n={n} D+={max(d_out)} D-={max(d_in)} dig={digons} trans={trans} min_thm21p={min_margin} dom_fails={dom_fails}")
    return min_margin, dom_fails

# Construction 1: G_hop2(k, m, L): leaves L_{c,j} -> (H_c \ {h_{c,j}}) u {h_{c+2, j}}
for k in [4, 5]:
    for m in [3, 4, 5]:
        for L in [3, 4, 5, 6]:
            stride = m * (1 + L)
            n = k * stride
            adj = [set() for _ in range(n)]
            def hub(c, j): return (c % k) * stride + j
            def leaf(c, j, l): return (c % k) * stride + m + j * L + l
            for c in range(k):
                for j in range(m):
                    h = hub(c, j)
                    for j2 in range(m):
                        adj[h].add(hub(c + 1, j2))
                    for l in range(L):
                        lf = leaf(c, j, l)
                        adj[h].add(lf)
                        for j2 in range(m):
                            if j2 != j:
                                adj[lf].add(hub(c, j2))
                        adj[lf].add(hub(c + 2, j))
            res = test_graph(n, adj, f"G_hop2({k},{m},{L})", num_orders=6)
            if res and res[0] >= 0 and res[1] == 0:
                print("  >>> HIT! PASSES BOTH THM 2.1+ AND CLEAN-DOM EXCLUSION! <<<")

# Construction 2: G_cycle_guard(k, m, L):
# Add a guard cycle G_c (m vertices g_{c,j} in layer c, or 1 vertex per layer):
# Wait: what if leaf l_{c,j,l} -> (H_c \ {h_{c,j}}) u {g_{c,j}},
# and g_{c,j} -> H_{c+1} u L_{c,j}'? No, simpler:
# What if EACH leaf l_{c,j,l} has its own private guard? No, guard needs large S_iso!
# What if we add a second hub ring B_c = {b_{c,0}, ..., b_{c,m-1}} where:
# h_{c,j} -> H_{c+1} u L_{c,j}
# b_{c,j} -> B_{c+1} u M_{c,j} (with M_{c,j} = leaves of b_{c,j}, M_{c,j} -> B_c \ {b_{c,j}} u {h_{c,j}})
# l_{c,j,l} -> (H_c \ {h_{c,j}}) u {b_{c,j}}!
print("\n--- Testing Coupled 2-Ring Guard Construction G_2ring(k, m, L) ---")
for k in [3]:
    for m in [3, 4]:
        for L in [4, 5, 6]:
            # 2 rings: ring 0 (H, L) and ring 1 (B, M)
            # In each ring r in {0,1}, layer c has m hubs h(r,c,j) and m*L leaves lf(r,c,j,l).
            # h(r,c,j) -> all h(r,c+1,j2) and all lf(r,c,j,l)
            # lf(r,c,j,l) -> h(r,c,j2) for j2!=j AND h(1-r, c, j)!!
            # Wait: check transitive-out arcs:
            # N^+(lf(r,c,j,l)) = {h(r,c,j2) : j2!=j} u {h(1-r,c,j)}. No arcs between ring 0 hubs and ring 1 hubs!
            # N^+(h(r,c,j)) = H(r,c+1) u L(r,c,j). No arcs between H(r,c+1) and L(r,c,j)!
            # So ZERO digons and ZERO transitive-out arcs!
            stride = m * (1 + L)
            n = 2 * k * stride
            adj = [set() for _ in range(n)]
            def hub(r, c, j): return r * (k * stride) + (c % k) * stride + j
            def leaf(r, c, j, l): return r * (k * stride) + (c % k) * stride + m + j * L + l
            for r in range(2):
                for c in range(k):
                    for j in range(m):
                        h = hub(r, c, j)
                        for j2 in range(m):
                            adj[h].add(hub(r, c + 1, j2))
                        for l in range(L):
                            lf = leaf(r, c, j, l)
                            adj[h].add(lf)
                            for j2 in range(m):
                                if j2 != j:
                                    adj[lf].add(hub(r, c, j2))
                            adj[lf].add(hub(1 - r, c, j))
            res = test_graph(n, adj, f"G_2ring({k},{m},{L})", num_orders=6)
            if res and res[0] >= 0 and res[1] == 0:
                print("  >>> HIT! PASSES BOTH THM 2.1+ AND CLEAN-DOM EXCLUSION! <<<")
