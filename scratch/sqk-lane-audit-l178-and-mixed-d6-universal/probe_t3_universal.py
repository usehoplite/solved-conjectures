import random
from itertools import combinations


def build_circulant(n, steps):
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    for u in range(n):
        for s in steps:
            v = (u + s) % n
            adj[u].add(v)
            radj[v].add(u)
    return n, adj, radj


def build_F21():
    """F_21: Cayley digraph on Z_7 x Z_3 (or standard Paley/Frobenius 21-vertex 2-regular / 3-regular? Wait: build standard F21 = Z_21 Cayley with {1, 4, 16} or 3-regular)."""
    # Standard F_21 in SQK literature is the 21-vertex Frobenius digraph: Z_21 with quadratic/cubic residues {1, 4, 16} (3-regular, vertex-transitive, alpha=6? Let's check!)
    # Wait: in Z_21, 1*4=4, 4*4=16, 16*4=64=1 (mod 21), so {1,4,16} is a multiplicative subgroup of order 3; oriented since -1=20 not in {1,4,16}.
    return build_circulant(21, [1, 4, 16])


def all_indep_sets(n, adj):
    # Undirected adjacency bitmask
    uadj = [0] * n
    for u in range(n):
        for v in adj[u]:
            uadj[u] |= (1 << v)
            uadj[v] |= (1 << u)
    res = []
    def bt(i, mask, forb):
        if i == n:
            if mask:
                res.append(mask)
            return
        bt(i + 1, mask, forb)
        if not ((forb >> i) & 1):
            bt(i + 1, mask | (1 << i), forb | uadj[i])
    bt(0, 0, 0)
    return res


def is_out_qk(n, adj_mask, mask):
    r1 = mask
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        r1 |= adj_mask[u]
    r2 = r1
    m = r1
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        r2 |= adj_mask[u]
    return r2 == (1 << n) - 1


def check_universal_properties(name, n, adj, radj):
    adj_mask = [0] * n
    radj_mask = [0] * n
    for u in range(n):
        for v in adj[u]:
            adj_mask[u] |= (1 << v)
            radj_mask[v] |= (1 << u)
    full = (1 << n) - 1

    indep = all_indep_sets(n, adj)
    out_qks = [m for m in indep if is_out_qk(n, adj_mask, m)]
    in_qks = [m for m in indep if is_out_qk(n, radj_mask, m)]
    min_out_qk = min(m.bit_count() for m in out_qks)
    min_in_qk = min(m.bit_count() for m in in_qks)

    # Property 1: Exists nonempty IS I with |N+(I)| >= |I| AND D - N+[I] is source-free
    prop1 = False
    # Property 2: Exists nonempty IS I with |N+(I)| >= |I| AND ZERO backward arcs from H = D - N+[I] to I
    prop2 = False
    # Property 3: Exists nonempty IS I with |N+(I) U N-(I)| >= |I|? (Trivial for any vertex with d+>=1!)
    # Actually: Exists nonempty IS I with ZERO backward arcs from D - N+[I] to I AND |N+(I)| >= |I|? That IS prop2!
    # Property 3 (Stronger): Exists nonempty IS I with N-(I) <= N+(I) (i.e. zero backward arcs from D - N+[I] to I!)
    prop3_zero_back = False
    # Property 4: Exists reverse-QK R (in-QK of D) such that |N+(R)| >= |R|?
    prop4_revqk_expand = False
    # Property 5: Exists reverse-QK R (in-QK of D) and out-QK Q of D that are DISJOINT (Q & R == 0)?
    # Or even stronger: every rev-QK R has |R| <= n/2?
    # Property 6: Exists nonempty IS I such that |N+(I)| - |N-(I) \ N+(I)| >= |I| (i.e. deleting N+[I] U N-(I) has net gain >= 0)?
    # Wait: if we delete N+[I] U N-(I), we lose |N+(I) U N-(I)| + |I| vertices, and only uncovered sources U_bad = N+(N-(I)\N+(I))?
    # Let's check exact Property 6: Exists nonempty IS I with |N+(I)| >= |I| + |N-(I) \ N+(I)|!
    prop6_net_out = False
    # Property 7: Exists Q in out_qks AND R in in_qks with Q == R (simultaneous out-QK and in-QK!)?
    both_qks = set(out_qks) & set(in_qks)
    min_both = min((m.bit_count() for m in both_qks), default=None)
    # Property 8: Exists Q in out_qks and R in in_qks with Q & R == 0 and |Q| + |R| <= n?
    disj_qr = any((q & r) == 0 for q in out_qks for r in in_qks)

    for I in indep:
        sz = I.bit_count()
        np = 0
        nm = 0
        m = I
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            np |= adj_mask[u]
            nm |= radj_mask[u]
        np &= ~I
        nm &= ~I
        H = full & ~(I | np)
        # Check if H is source-free
        sf = True
        mh = H
        while mh:
            u = (mh & -mh).bit_length() - 1
            mh &= mh - 1
            if (radj_mask[u] & H) == 0:
                sf = False
                break
        if sf and np.bit_count() >= sz:
            prop1 = True
        # Zero backward arcs from H to I <=> (nm & H) == 0 <=> nm <= np
        if (nm & H) == 0:
            prop3_zero_back = True
            if np.bit_count() >= sz:
                prop2 = True
        if np.bit_count() >= sz + (nm & ~np).bit_count():
            prop6_net_out = True

    for R in in_qks:
        sz = R.bit_count()
        np = 0
        m = R
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            np |= adj_mask[u]
        np &= ~R
        if np.bit_count() >= sz:
            prop4_revqk_expand = True
            break

    return {
        "name": name, "n": n, "min_out": min_out_qk, "min_in": min_in_qk,
        "P1_sf_exp": prop1, "P2_zback_exp": prop2, "P3_zback": prop3_zero_back,
        "P4_rev_exp": prop4_revqk_expand, "P6_net_out": prop6_net_out,
        "P7_both": min_both, "P8_disj_qr": disj_qr,
    }


def is_strongly_connected(n, adj):
    for s in range(n):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


for name, builder in [
    ("P_7 (Paley 7)", lambda: build_circulant(7, [1, 2, 4])),
    ("C_11(1,2,4)", lambda: build_circulant(11, [1, 2, 4])),
    ("C_11(1,3,4,5,9)", lambda: build_circulant(11, [1, 3, 4, 5, 9])),
    ("C_9(1,2,4)", lambda: build_circulant(9, [1, 2, 4])),
    ("C_7(1,2)", lambda: build_circulant(7, [1, 2])),
]:
    n, adj, radj = builder()
    res = check_universal_properties(name, n, adj, radj)
    print(res)

# Also test 200 random strongly connected digraphs n=6..10 (both oriented and with digons)
random.seed(12345)
stats = {k: 0 for k in ["total", "P1_sf_exp", "P2_zback_exp", "P3_zback", "P4_rev_exp", "P6_net_out", "P7_both", "P8_disj_qr"]}
fails = {k: None for k in ["P1_sf_exp", "P2_zback_exp", "P3_zback", "P4_rev_exp", "P6_net_out", "P7_both", "P8_disj_qr"]}
for trial in range(500):
    n = random.randint(6, 10)
    p = random.uniform(0.2, 0.45)
    oriented = (trial % 2 == 0)
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            if oriented and u in adj[v]:
                continue
            if random.random() < p:
                adj[u].add(v)
                radj[v].add(u)
    if not is_strongly_connected(n, adj):
        continue
    res = check_universal_properties(f"rand_{trial}_n{n}_{'ori' if oriented else 'dig'}", n, adj, radj)
    stats["total"] += 1
    for k in ["P1_sf_exp", "P2_zback_exp", "P3_zback", "P4_rev_exp", "P6_net_out", "P8_disj_qr"]:
        if res[k]:
            stats[k] += 1
        elif fails[k] is None:
            fails[k] = (res["name"], n, [sorted(a) for a in adj])
    if res["P7_both"] is not None:
        stats["P7_both"] += 1
    elif fails["P7_both"] is None:
        fails["P7_both"] = (res["name"], n, [sorted(a) for a in adj])

print("\nRandom SC digraphs n=6..10 summary:")
print(stats)
for k, v in fails.items():
    if v is not None:
        print(f"  First fail for {k}: {v[0]} (n={v[1]})")
