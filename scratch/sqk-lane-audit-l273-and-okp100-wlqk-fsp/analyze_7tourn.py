import itertools
from fractions import Fraction
import random

def is_trans(adj, mask):
    k = mask.bit_count()
    if k <= 2: return True
    seen = 0
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        d = (adj[v] & mask).bit_count()
        if (seen >> d) & 1: return False
        seen |= 1 << d
        m ^= lsb
    return True

def minimal_bad_sets_tourn(adj, n=7):
    full = (1 << n) - 1
    bads = set()
    def dfs(rem, bad):
        if is_trans(adj, rem):
            bads.add(bad)
            return
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            out_v = adj[v] & rem
            dfs(rem & ~(out_v | (1 << v)), bad | out_v)
            m ^= lsb
    dfs(full, 0)
    bads = sorted(bads, key=lambda x: x.bit_count())
    minimal = []
    for b in bads:
        if not any((mb & b) == mb for mb in minimal):
            minimal.append(b)
    return minimal

def canonical_tourn(adj, n=7):
    # Canonical form by score sequence + small search over score-preserving permutations
    degs = [adj[i].bit_count() for i in range(n)]
    # Group vertices by out-degree
    groups = {}
    for i, d in enumerate(degs):
        groups.setdefault(d, []).append(i)
    ordered_keys = sorted(groups.keys())
    # Generate permutations respecting out-degree groups
    group_perms = [list(itertools.permutations(groups[k])) for k in ordered_keys]
    best = None
    for combo in itertools.product(*group_perms):
        perm = [v for g in combo for v in g]
        inv = [0]*n
        for idx, v in enumerate(perm):
            inv[v] = idx
        code = []
        for i in range(n):
            u = perm[i]
            m = 0
            for j in range(n):
                if (adj[u] >> perm[j]) & 1:
                    m |= 1 << j
            code.append(m)
        t = tuple(code)
        if best is None or t < best:
            best = t
    return best

# Exact simplex / Farkas check: does there exist p >= 0, sum p_j = 1 such that
# for all v in 0..n-1, sum_{j: v in B_j} p_j <= 1/2?
def exact_lp_closes(bads, n=7):
    # Use scipy if available, then verify/round to exact Fraction!
    try:
        from scipy.optimize import linprog
        import numpy as np
        m = len(bads)
        # Minimize t s.t. A p - t <= 0, sum p = 1, p >= 0
        # Variables: p_0..p_{m-1}, t
        c = [0.0]*m + [1.0]
        A_ub = []
        b_ub = [0.0]*n
        for v in range(n):
            row = [1.0 if ((b >> v) & 1) else 0.0 for b in bads] + [-1.0]
            A_ub.append(row)
        A_eq = [[1.0]*m + [0.0]]
        b_eq = [1.0]
        bounds = [(0.0, None)]*m + [(0.0, 1.0)]
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
        return res.fun, res.x[:m]
    except ImportError:
        return None, None

classes = {}
with open("scratch/sqk-lane-audit-l273-and-okp100-wlqk-fsp/t7_survivors.txt") as f:
    for line in f:
        parts = list(map(int, line.split()))
        adj = parts[:7]
        min_b = parts[7]
        can = canonical_tourn(adj, 7)
        if can not in classes:
            classes[can] = [0, min_b, adj]
        classes[can][0] += 1

print(f"Total distinct isomorphism classes among 7,520 survivors: {len(classes)}")
for idx, (can, (cnt, min_b, adj)) in enumerate(sorted(classes.items(), key=lambda kv: -kv[1][0])):
    degs = sorted(x.bit_count() for x in adj)
    bads = minimal_bad_sets_tourn(adj, 7)
    val, p = exact_lp_closes(bads, 7)
    # Check if sink exists or C3->C3 or Thm 2.12 applies
    # Actually check Theorem 2.12: independent sets on a tournament are singletons!
    # Does T have a sink? (min deg == 0)
    print(f"  Class {idx+1}: count={cnt}, scores={degs}, min_bad={min_b}, num_min_bads={len(bads)}, LP_min_max_bad={val}")
