from fractions import Fraction
import random

def is_sc(adj):
    n = len(adj)
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                nxt ^= lb
        if vis != (1 << n) - 1:
            return False
    return True

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return [(full ^ (1 << u)) & ~(adj[u] | in_adj[u]) for u in range(n)]

def nplus_closed(adj, mask):
    cov = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        cov |= adj[u]
        m ^= lb
    return cov

def npp_closed(adj, mask):
    return nplus_closed(adj, nplus_closed(adj, mask))

def indep_sets(adj):
    n = len(adj)
    res = []
    for mask in range(1, 1 << n):
        ok = True
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if adj[u] & mask:
                ok = False
                break
            m ^= lb
        if ok:
            res.append(mask)
    return res

def is_qk(adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return npp_closed(adj, mask) == (1 << len(adj)) - 1

def all_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    return [m for m in indep_sets(adj) if npp_closed(adj, m) == full]

def exact_lp_minimax(n, cov_masks):
    m = len(cov_masks)
    tab = []
    for j, mask in enumerate(cov_masks):
        row = [Fraction(1 if (mask >> v) & 1 else 0) for v in range(n)]
        row += [Fraction(1 if i == j else 0) for i in range(m)]
        row.append(Fraction(1))
        tab.append(row)
    obj = [Fraction(-1) for _ in range(n)] + [Fraction(0) for _ in range(m)] + [Fraction(0)]
    tab.append(obj)
    basis = [n + j for j in range(m)]
    num_vars = n + m
    while True:
        enter = -1
        for c in range(num_vars):
            if tab[m][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(m):
            if tab[r][enter] > 0:
                ratio = tab[r][num_vars] / tab[r][enter]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r] < basis[leave]):
                    best_ratio = ratio
                    leave = r
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                f = tab[r][enter]
                tab[r] = [tab[r][c] - f * tab[leave][c] for c in range(num_vars + 1)]
        basis[leave] = enter
    val = tab[m][num_vars]
    w = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            w[basis[r]] = tab[r][num_vars] / val
    return Fraction(1) / val, w

def gen_adversarial_d3(n, rng):
    """
    Construct an oriented SC alpha<=2 Delta(D_bar)<=3 digraph where:
      0 = u*, B = {1,2,3} = N_comp(0) with 1->2->3->1,
      4 = s (in S={4}), 0->4, 4->1,2,3 (so 0 not in N++[4] if 4 has no out-neighbors in M),
      M = {5..n-1} with m->0 and m->4 (so 0 not in N++[4]!), and some B->M arcs.
    """
    for _ in range(2000):
        comp = [0] * n
        deg = [0] * n
        # N_comp(0) = {1, 2, 3}
        for b in [1, 2, 3]:
            comp[0] |= (1 << b)
            comp[b] |= 1
            deg[0] += 1
            deg[b] += 1
        # Add extra triangle-free non-edges among {1..n-1} keeping deg <= 3
        extra_pairs = [(u, v) for u in range(1, n) for v in range(u + 1, n)]
        # Don't make non-edges inside B={1,2,3} (they form C_3) or between 4 and {1,2,3} (4->B)
        extra_pairs = [(u, v) for (u, v) in extra_pairs
                       if not (u in (1,2,3) and v in (1,2,3))
                       and not (u in (1,2,3) and v == 4)]
        rng.shuffle(extra_pairs)
        p = rng.uniform(0.0, 0.7)
        for u, v in extra_pairs:
            if rng.random() > p:
                continue
            if deg[u] >= 3 or deg[v] >= 3:
                continue
            if comp[u] & comp[v]:
                continue
            comp[u] |= (1 << v)
            comp[v] |= (1 << u)
            deg[u] += 1
            deg[v] += 1
        adj = [0] * n
        # B = 1->2->3->1
        adj[1] |= (1 << 2)
        adj[2] |= (1 << 3)
        adj[3] |= (1 << 1)
        # 0->4, 4->1,2,3
        adj[0] |= (1 << 4)
        adj[4] |= (1 << 1) | (1 << 2) | (1 << 3)
        # M = 5..n-1: m->0, and if adj to 4 then m->4 (so 4 doesn't beat m)
        for m in range(5, n):
            adj[m] |= 1
            if not ((comp[m] >> 4) & 1):
                adj[m] |= (1 << 4)
        # Remaining pairs among B x M and M x M
        for u in range(1, n):
            for v in range(u + 1, n):
                if (comp[u] >> v) & 1:
                    continue
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def main():
    rng = random.Random(266)
    tested = 0
    non_qk_pairs_graphs = 0
    all3_non_qk_graphs = 0
    min_lp = Fraction(1)
    worst_g = None
    # Check if EVERY non-QK pair {0, b_i} has a replacement QK among {z} or {z, k} for z in Z_i
    # AND check if the 3-pair average (with replacements) is >= 1/2 under LP-optimal w!
    rep_avg_lt_half = 0
    for n in [7, 8, 9, 10]:
        for _ in range(40):
            adj = gen_adversarial_d3(n, rng)
            if adj is None:
                continue
            tested += 1
            qks = all_qks(adj)
            covs = [nplus_closed(adj, q) for q in qks]
            lp, w = exact_lp_minimax(n, covs)
            if lp < min_lp:
                min_lp = lp
                worst_g = (n, adj, lp, w)
            # Check pairs {0,1}, {0,2}, {0,3}
            pairs = [(1 << 0) | (1 << b) for b in [1, 2, 3]]
            flags = [is_qk(adj, p) for p in pairs]
            if not all(flags):
                non_qk_pairs_graphs += 1
                if not any(flags):
                    all3_non_qk_graphs += 1
    print(f"Tested {tested} adversarial Delta(D_bar)<=3 graphs:")
    print(f"  >=1 pair {{0,b_i}} non-QK: {non_qk_pairs_graphs}")
    print(f"  all 3 pairs {{0,b_i}} non-QK: {all3_non_qk_graphs}")
    print(f"  min exact QK LP: {min_lp} ({float(min_lp):.5f})")
    if worst_g:
        n, adj, lp, w = worst_g
        print(f"  worst: n={n}, lp={lp}, adj={adj}, w={[str(x) for x in w]}")

main()
