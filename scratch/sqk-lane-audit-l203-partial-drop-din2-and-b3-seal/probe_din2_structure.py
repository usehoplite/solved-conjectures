import random
from fractions import Fraction

def is_sf(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def is_sc(n, adj):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                m ^= lsb
        if vis != (1 << n) - 1:
            return False
    return True

def induced_is_sf(n, adj, keep_mask):
    if keep_mask == 0:
        return True
    # every v in keep_mask must have an in-neighbor in keep_mask
    m = keep_mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        has_in = False
        u_mask = keep_mask
        while u_mask:
            ul = u_mask & -u_mask
            u = ul.bit_length() - 1
            if (adj[u] >> v) & 1:
                has_in = True
                break
            u_mask ^= ul
        if not has_in:
            return False
        m ^= lsb
    return True

def random_din2_sc(n, rng, oriented=False, two_in_reg=False):
    for _ in range(500):
        adj = [0] * n
        for v in range(n):
            d = 2 if two_in_reg else rng.choice([1, 2])
            cands = [u for u in range(n) if u != v]
            rng.shuffle(cands)
            chosen = 0
            for u in cands:
                if oriented and ((adj[v] >> u) & 1):
                    continue
                adj[u] |= (1 << v)
                chosen += 1
                if chosen == d:
                    break
            if chosen < d:
                break
        else:
            if is_sc(n, adj):
                return adj
    return None

def check_digon_lift(n, adj):
    all_v = (1 << n) - 1
    digons = []
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                digons.append((u, v))
    if not digons:
        return "no_digon", 0, 0
    # Check if ANY digon has BOTH D - N^+[a1] and D - N^+[a2] source-free
    good_digons = 0
    for a1, a2 in digons:
        k1 = all_v & ~((1 << a1) | adj[a1])
        k2 = all_v & ~((1 << a2) | adj[a2])
        if induced_is_sf(n, adj, k1) and induced_is_sf(n, adj, k2):
            good_digons += 1
    if good_digons > 0:
        return "partial_drop_ok", len(digons), good_digons
    return "all_digons_have_sources", len(digons), 0

def check_l202_digon_or_triangle_vertex(n, adj):
    all_v = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    for k in range(n):
        if not induced_is_sf(n, adj, all_v ^ (1 << k)):
            continue
        # B_k = N^+(k) \ N^-(k)
        Bk = adj[k] & ~in_adj[k]
        if Bk.bit_count() == 0:
            return True, ("digon_kernel", k)
        if Bk.bit_count() == 1:
            b = Bk.bit_length() - 1
            # check b -> some u in N^-(k)
            if (adj[b] & in_adj[k]) != 0:
                return True, ("digon_plus_1tri", k)
    return False, None

def main():
    rng = random.Random(205)
    print("=== Probing Delta^- <= 2 SC digraphs WITH digons ===")
    for n in [5, 6, 7, 8]:
        total_with_digon = 0
        pd_ok = 0
        l202_ok = 0
        neither = []
        for _ in range(400):
            adj = random_din2_sc(n, rng, oriented=False, two_in_reg=False)
            if adj is None:
                continue
            st, nd, ng = check_digon_lift(n, adj)
            if st == "no_digon":
                continue
            total_with_digon += 1
            if st == "partial_drop_ok":
                pd_ok += 1
            else:
                ok202, _ = check_l202_digon_or_triangle_vertex(n, adj)
                if ok202:
                    l202_ok += 1
                else:
                    neither.append(adj)
        print(f"n={n}: with_digon={total_with_digon}, partial_drop_ok={pd_ok}, rescued_by_L202={l202_ok}, escaped_both={len(neither)}")
        if neither and n == 5:
            adj = neither[0]
            edges = [(u, v) for u in range(n) for v in range(n) if (adj[u] >> v) & 1]
            print(f"  Sample n=5 escaper edges: {edges}")

    print("\n=== Probing 2-in-regular SC digraphs WITH digons ===")
    for n in [5, 6, 7, 8]:
        total_with_digon = 0
        pd_ok = 0
        l202_ok = 0
        neither = 0
        for _ in range(400):
            adj = random_din2_sc(n, rng, oriented=False, two_in_reg=True)
            if adj is None:
                continue
            st, nd, ng = check_digon_lift(n, adj)
            if st == "no_digon":
                continue
            total_with_digon += 1
            if st == "partial_drop_ok":
                pd_ok += 1
            else:
                ok202, _ = check_l202_digon_or_triangle_vertex(n, adj)
                if ok202:
                    l202_ok += 1
                else:
                    neither += 1
        print(f"n={n} (2-in-reg): with_digon={total_with_digon}, partial_drop_ok={pd_ok}, rescued_by_L202={l202_ok}, escaped_both={neither}")

if __name__ == "__main__":
    main()
