from fractions import Fraction
from itertools import permutations

def N1_closed(adj, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def is_indep(adj, mask):
    m = mask
    while m:
        lsb = m & -m
        if adj[lsb.bit_length() - 1] & mask:
            return False
        m ^= lsb
    return True

def is_dag(adj, mask):
    rem = mask
    while rem:
        found = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (adj[u] & rem) == 0:
                found |= lsb
            m ^= lsb
        if not found:
            return False
        rem ^= found
    return True

def mask_to_list(mask):
    res = []
    while mask:
        lsb = mask & -mask
        res.append(lsb.bit_length() - 1)
        mask ^= lsb
    return res

def canon(adj):
    n = len(adj)
    best = None
    for p in permutations(range(n)):
        inv = [0] * n
        for i, v in enumerate(p):
            inv[v] = i
        a = [0] * n
        for u in range(n):
            m = adj[p[u]]
            nm = 0
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                nm |= 1 << inv[v]
                m ^= lsb
            a[u] = nm
        t = tuple(a)
        if best is None or t < best:
            best = t
    return best

samples = [
    [16,53,57,51,32,1],
    [14,52,56,50,33,1],
    [54,16,58,51,32,2],
    [52,13,56,49,34,2],
    [28,33,42,50,38,1],
    [2,32,43,51,39,1],
]

seen = {}
for adj in samples:
    c = canon(adj)
    if c not in seen:
        seen[c] = adj
        n = 6
        edges = [(u, v) for u in range(n) for v in range(n) if (adj[u] >> v) & 1]
        non_edges = [(u, v) for u in range(n) for v in range(u+1, n) if not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1)]
        out_degs = [adj[u].bit_count() for u in range(n)]
        in_degs = [sum((adj[v] >> u) & 1 for v in range(n)) for u in range(n)]
        isets = [m for m in range(1, 64) if is_indep(adj, m)]
        # Check 1-step, 2-step, 3-step bad sets
        def get_kstep_bad(k):
            # BFS/DFS of k steps
            bads = set()
            def dfs(rem, bad, depth):
                if is_dag(adj, rem):
                    bads.add(bad)
                    return
                if depth == 0:
                    return
                for S in isets:
                    if (S & rem) != S:
                        continue
                    B = (N1_closed(adj, S) & rem) & ~S
                    dfs(rem ^ (S | B), bad | B, depth - 1)
            dfs(63, 0, k)
            return bads
        b1 = get_kstep_bad(1)
        b2 = get_kstep_bad(2)
        b3 = get_kstep_bad(3)
        # Minimal bad sets
        def minimal(bs):
            return [b for b in bs if not any(b2 != b and (b2 & b) == b2 for b2 in bs)]
        print("=== Isomorphism class ===")
        print("  adj =", adj)
        print("  out_degs =", out_degs, "in_degs =", in_degs)
        print("  non_edges =", non_edges)
        print("  indep sets of size >=2:", [mask_to_list(m) for m in isets if m.bit_count() >= 2])
        print("  minimal 1-step bads:", [mask_to_list(b) for b in minimal(b1)])
        print("  minimal 2-step bads:", [mask_to_list(b) for b in minimal(b2)])
        print("  minimal 3-step bads:", [mask_to_list(b) for b in minimal(b3)])
        # Check if 2-step + Thm 2.12 is ACTUALLY feasible using scipy or simple exact test!
        # Print the Thm 2.12 inequalities for size-1 and size-2 indep sets
        for S in isets:
            B = N1_closed(adj, S) & ~S
            if S.bit_count() == 1 or B.bit_count() <= 3:
                print(f"    Thm2.12: S={mask_to_list(S)} -> N+(S)={mask_to_list(B)}")
