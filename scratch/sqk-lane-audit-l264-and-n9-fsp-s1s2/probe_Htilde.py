import random
from fractions import Fraction
from probe_targets import solve_wlqk_lp

def get_Htilde_qks(n_B, n_M, adj_H, a_to_M_mask):
    """
    Vertices of H_tilde:
      0 = u*
      1..n_B = B (tournament)
      1+n_B .. n_B+n_M = M^- (all -> u*)
      a* = 1 + n_B + n_M (with u* -> a*, and a* -> m for m in a_to_M_mask)
    We ONLY allow QKs Q subseteq {0, 1, ..., n_B + n_M} (i.e. NOT containing a*).
    """
    n_H = 1 + n_B + n_M
    a_idx = n_H
    n_tot = n_H + 1
    full = (1 << n_tot) - 1
    adj = list(adj_H) + [0]
    adj[0] |= (1 << a_idx)
    adj[a_idx] = a_to_M_mask

    undir = [0] * n_H
    for u in range(n_H):
        for v in range(n_H):
            if ((adj_H[u] >> v) & 1) or ((adj_H[v] >> u) & 1):
                undir[u] |= (1 << v)

    qks = []
    def bt(v, cur, cov1):
        if v == n_H:
            if cur == 0:
                return
            cov2 = cov1
            m = cov1
            while m:
                lb = m & -m
                x = lb.bit_length() - 1
                cov2 |= adj[x]
                m ^= lb
            if cov2 == full:
                qks.append((cur, cov1))
            return
        bt(v + 1, cur, cov1)
        if (undir[v] & cur) == 0:
            bt(v + 1, cur | (1 << v), cov1 | (1 << v) | adj[v])
    bt(0, 0, 0)
    return qks

def is_Htilde_valid_sc(n_B, n_M, adj_H, a_to_M_mask, min_indeg=1):
    """Necessary SC condition from D + optional min_indeg on M^-."""
    M_start = 1 + n_B
    for m in range(M_start, M_start + n_M):
        indeg = 1 if ((a_to_M_mask >> m) & 1) else 0
        for u in range(1, M_start + n_M):
            if (adj_H[u] >> m) & 1:
                indeg += 1
        if indeg < min_indeg:
            return False
    for mask in range(1, 1 << n_M):
        S_bits = mask << M_start
        has_in = False
        if a_to_M_mask & S_bits:
            has_in = True
        if not has_in:
            for u in range(1, M_start + n_M):
                if not ((S_bits >> u) & 1):
                    if adj_H[u] & S_bits:
                        has_in = True
                        break
        if not has_in:
            return False
    return True

def test_Htilde(n_B, n_M, trials=400, min_indeg=1, no_src_B=False):
    rng = random.Random(5000 + n_B * 100 + n_M)
    n_H = 1 + n_B + n_M
    B = list(range(1, 1 + n_B))
    M = list(range(1 + n_B, n_H))
    min_t = Fraction(1)
    fails = 0
    worst = None
    tested = 0
    for _ in range(trials):
        adj_H = [0] * n_H
        for m in M:
            adj_H[m] |= 1  # m -> u*
        # B is tournament
        for i in range(n_B):
            for j in range(i + 1, n_B):
                u, v = B[i], B[j]
                if rng.random() < 0.5:
                    adj_H[u] |= (1 << v)
                else:
                    adj_H[v] |= (1 << u)
        # Track non-edges g (triangle-free!)
        g = [0] * n_H
        for b in B:
            g[0] |= (1 << b)
            g[b] |= 1
        pairs = []
        for u in range(1, n_H):
            for v in range(u + 1, n_H):
                if u in B and v in B:
                    continue
                pairs.append((u, v))
        rng.shuffle(pairs)
        for u, v in pairs:
            if (g[u] & g[v]) == 0 and rng.random() < 0.3:
                g[u] |= (1 << v)
                g[v] |= (1 << u)
            else:
                if rng.random() < 0.5:
                    adj_H[u] |= (1 << v)
                else:
                    adj_H[v] |= (1 << u)
        if no_src_B:
            B_mask = sum(1 << b for b in B)
            if any(((1 << b) | (adj_H[b] & B_mask)) == B_mask for b in B):
                continue
        # Random a_to_M_mask (even biased sparse to stress-test!)
        a_to_M = 0
        for m in M:
            if rng.random() < 0.3:
                a_to_M |= (1 << m)
        if not is_Htilde_valid_sc(n_B, n_M, adj_H, a_to_M, min_indeg=min_indeg):
            continue
        qks = get_Htilde_qks(n_B, n_M, adj_H, a_to_M)
        t_opt, w = solve_wlqk_lp(n_H + 1, qks)
        tested += 1
        if t_opt < min_t:
            min_t = t_opt
            worst = (adj_H, a_to_M, t_opt, w)
        if t_opt < Fraction(1, 2):
            fails += 1
    print(f"H_tilde (|B|={n_B}, |M-|={n_M}, d->={min_indeg}, noSrcB={no_src_B}): tested={tested}, min_t={min_t} ({float(min_t):.4f}), fails(<1/2)={fails}")
    if fails > 0 and worst is not None:
        adj_H, a_to_M, t_opt, w = worst
        print(f"  WORST: t={t_opt}, a_to_M={bin(a_to_M)}, adj_H={adj_H}, w={[str(x) for x in w]}")

print("--- |M-| = 1 (arbitrary |B|) ---")
for n_B in [3, 4, 5, 6]:
    test_Htilde(n_B, 1, trials=300, min_indeg=1)
print("--- |M-| >= 2 with delta^-(M^-) >= 2 ---")
for (n_B, n_M) in [(3,2), (4,2), (5,2), (3,3), (4,3)]:
    test_Htilde(n_B, n_M, trials=400, min_indeg=2, no_src_B=True)
