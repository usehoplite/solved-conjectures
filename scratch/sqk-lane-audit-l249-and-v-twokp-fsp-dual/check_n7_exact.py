from itertools import combinations
from probe_structure import is_okp_mask, is_two_kp

def has_induced_c3(n, adj, mask):
    verts = [i for i in range(n) if (mask >> i) & 1]
    for a, b, c in combinations(verts, 3):
        ab = (adj[a] >> b) & 1
        ba = (adj[b] >> a) & 1
        bc = (adj[b] >> c) & 1
        cb = (adj[c] >> b) & 1
        ca = (adj[c] >> a) & 1
        ac = (adj[a] >> c) & 1
        # pure oriented 3-cycle: either a->b->c->a (no reverse) or a->c->b->a (no reverse)
        if (ab and bc and ca and not (ba or cb or ac)) or (ac and cb and ba and not (ca or bc or ab)):
            return True
    return False

def check_all_4v():
    pairs = list(combinations(range(4), 2))
    mismatches = 0
    for code in range(4 ** 6):
        adj = [0] * 4
        x = code
        for u, v in pairs:
            s = x & 3
            x >>= 2
            if s & 1:
                adj[u] |= (1 << v)
            if s & 2:
                adj[v] |= (1 << u)
        okp = is_okp_mask(4, adj, 15)
        c3 = has_induced_c3(4, adj, 15)
        if okp != (not c3):
            mismatches += 1
            if mismatches <= 5:
                print("4v mismatch!", adj, "okp=", okp, "c3=", c3)
    print(f"All 4096 4-vertex digraphs checked: mismatches between OKP and no-induced-C3 = {mismatches}")

def check_all_5v_blocking():
    # Only oriented arcs can be in an induced C3; digons/non-edges are equivalent for induced C3s.
    # So iterate over all 3^10 oriented graphs on 5 vertices.
    pairs = list(combinations(range(5), 2))
    blocking_c3_sets = set()
    blocking_graphs = []
    for code in range(3 ** 10):
        adj = [0] * 5
        x = code
        for u, v in pairs:
            s = x % 3
            x //= 3
            if s == 1:
                adj[u] |= (1 << v)
            elif s == 2:
                adj[v] |= (1 << u)
        # Check if every 4-subset has an induced C3
        all_hit = True
        for skip in range(5):
            if not has_induced_c3(5, adj, 31 ^ (1 << skip)):
                all_hit = False
                break
        if all_hit:
            # Record the set of C3 triples
            c3s = frozenset(
                (a, b, c) for a, b, c in combinations(range(5), 3)
                if has_induced_c3(5, adj, (1 << a) | (1 << b) | (1 << c))
            )
            if c3s not in blocking_c3_sets:
                blocking_c3_sets.add(c3s)
                blocking_graphs.append((adj, c3s))
    print(f"Total distinct C3-hypergraphs on 5 vertices hitting all 4-subsets: {len(blocking_c3_sets)}")
    sizes = sorted(set(len(c) for _, c in blocking_graphs))
    print(f"Possible |C3(W)| sizes: {sizes}")
    # For each blocking W, how many OKP triples T exist, and what are the complementary pairs W \ T?
    min_okp_triples = min(10 - len(c) for _, c in blocking_graphs)
    print(f"Min number of OKP triples in W: {min_okp_triples}")

    # Now check: for a canonical blocking W (up to isomorphism? just test one of each |C3| or all!),
    # can we add TWO vertices u, v (with NO arc between u,v, or digon u<->v) so that EVERY split fails?
    # Wait: a 3+4 split where A = {u, v, w} is ALREADY blocked by W!
    # What about 3+4 splits where A = T (an OKP triple in W) and B = {u, v} u (W \ T)?
    # B is NOT OKP iff (W \ T) forms an induced C3 with u OR with v!
    # Notice W \ T is a pair {a, b} in W. For {a, b, u} to be an induced C3, {a, b} MUST be an oriented arc in W!
    # Let's check for EVERY blocking W: how many non-C3 triples T have W \ T being an oriented arc, vs non-arc?
    # Even better: check if there exists ANY assignment of arcs between {u, v} and W (each in {none, ->, <-})
    # that blocks ALL 3+4 splits (ignoring 2+5 splits, which could only help Two-KP)!
    # Wait: a 3+4 split can ALSO have u in A (size 3) and v in B (size 4), or vice versa!
    # Let's test if ANY 7-vertex digraph with a non-edge {u, v} can be non-Two-KP!
    # Wait: just check the canonical representatives of blocking_graphs (group by |C3| and degree sequence)
    reps = {}
    for adj, c3s in blocking_graphs:
        degs = tuple(sorted((bin(adj[i]).count('1'), sum((adj[j]>>i)&1 for j in range(5))) for i in range(5)))
        key = (len(c3s), degs)
        if key not in reps:
            reps[key] = (adj, c3s)
    print(f"Distinct (|C3|, deg-seq) classes of blocking 5v graphs: {len(reps)}")
    for key, (adj, c3s) in sorted(reps.items()):
        print(f"  class {key}: |C3|={len(c3s)}")

if __name__ == '__main__':
    check_all_4v()
    check_all_5v_blocking()
