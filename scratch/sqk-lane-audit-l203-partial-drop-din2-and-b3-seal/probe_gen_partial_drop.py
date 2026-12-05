import itertools
import random
from probe_din2_structure import is_sc, induced_is_sf, random_din2_sc, check_l202_digon_or_triangle_vertex

def has_gen_partial_drop(n, adj, max_k=3):
    """
    Search for disjoint non-empty independent sets A1, A2 (|A1|, |A2| <= max_k) such that:
      1. A2 <= N^+(A1) and A1 <= N^+(A2)
      2. For every a in A1: |N^-(a) \ N^+[A1]| <= 1  (automatic if Delta^- <= 2!)
         For every b in A2: |N^-(b) \ N^+[A2]| <= 1
      3. D - N^+[A1] and D - N^+[A2] are both source-free!
    """
    all_v = (1 << n) - 1
    # Enumerate independent sets of size 1..max_k
    ind_sets = []
    for k in range(1, min(max_k, n) + 1):
        for comb in itertools.combinations(range(n), k):
            ok = True
            for i in range(k):
                for j in range(i + 1, k):
                    u, v = comb[i], comb[j]
                    if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                mask = 0
                nout = 0
                for u in comb:
                    mask |= (1 << u)
                    nout |= adj[u]
                nclosed = mask | nout
                keep = all_v & ~nclosed
                if induced_is_sf(n, adj, keep):
                    ind_sets.append((mask, nout))
    # Check pairs (A1, A2)
    m = len(ind_sets)
    for i in range(m):
        m1, out1 = ind_sets[i]
        for j in range(i + 1, m):
            m2, out2 = ind_sets[j]
            if (m1 & m2) != 0:
                continue
            if (m2 & ~out1) == 0 and (m1 & ~out2) == 0:
                return True, (m1, m2)
    return False, None

def main():
    rng = random.Random(205)
    print("=== Testing Generalized Partial-Drop (A1, A2) on 2-in-regular ORIENTED SC digraphs ===")
    for n in [5, 6, 7, 8, 9]:
        total = 0
        gpd_ok = 0
        l202_ok = 0
        escapers = []
        for _ in range(300):
            adj = random_din2_sc(n, rng, oriented=True, two_in_reg=True)
            if adj is None:
                continue
            total += 1
            ok, pair = has_gen_partial_drop(n, adj, max_k=3)
            if ok:
                gpd_ok += 1
            else:
                ok202, _ = check_l202_digon_or_triangle_vertex(n, adj)
                if ok202:
                    l202_ok += 1
                else:
                    escapers.append(adj)
        print(f"n={n}: total={total}, GenPartialDrop(<=3)={gpd_ok}, rescued_L202={l202_ok}, escaped={len(escapers)}")
        if escapers and n <= 7:
            adj = escapers[0]
            edges = [(u, v) for u in range(n) for v in range(n) if (adj[u] >> v) & 1]
            print(f"  Sample n={n} escaper: {edges}")

    print("\n=== Testing Generalized Partial-Drop (A1, A2) on general Delta^- <= 2 SC digraphs ===")
    for n in [5, 6, 7, 8]:
        total = 0
        gpd_ok = 0
        l202_ok = 0
        escapers = 0
        for _ in range(300):
            adj = random_din2_sc(n, rng, oriented=False, two_in_reg=False)
            if adj is None:
                continue
            total += 1
            ok, pair = has_gen_partial_drop(n, adj, max_k=3)
            if ok:
                gpd_ok += 1
            else:
                ok202, _ = check_l202_digon_or_triangle_vertex(n, adj)
                if ok202:
                    l202_ok += 1
                else:
                    escapers += 1
        print(f"n={n}: total={total}, GenPartialDrop(<=3)={gpd_ok}, rescued_L202={l202_ok}, escaped={escapers}")

if __name__ == "__main__":
    main()
