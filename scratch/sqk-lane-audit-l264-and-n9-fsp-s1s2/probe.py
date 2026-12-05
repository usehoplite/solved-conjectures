import random
from fractions import Fraction
from itertools import combinations, permutations

# ---------- Core Digraph Utilities ----------
def has_ok(n, adj, subset_mask):
    """Exact check whether D[subset_mask] has an out-kernel."""
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    k = len(verts)
    if k == 0:
        return True
    def bt(idx, cur_mask, dom_mask):
        if dom_mask == subset_mask:
            return True
        if idx == k:
            return False
        v = verts[idx]
        if (adj[v] & cur_mask) == 0:
            ok_in = True
            m = cur_mask
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                if (adj[u] >> v) & 1:
                    ok_in = False
                    break
                m ^= lb
            if ok_in:
                if bt(idx + 1, cur_mask | (1 << v), dom_mask | (1 << v) | (adj[v] & subset_mask)):
                    return True
        return bt(idx + 1, cur_mask, dom_mask)
    return bt(0, 0, 0)

def is_okp(n, adj, mask):
    """Check if every induced subdigraph of D[mask] has an out-kernel."""
    sub = mask
    while sub:
        if not has_ok(n, adj, sub):
            return False
        sub = (sub - 1) & mask
    return True

def is_two_okp(n, adj):
    """Check if V(D) can be partitioned into A u B with both OKP."""
    full = (1 << n) - 1
    okp_cache = {}
    def get_okp(m):
        if m not in okp_cache:
            okp_cache[m] = is_okp(n, adj, m)
        return okp_cache[m]
    for a in range(1, 1 << n, 2):
        b = full ^ a
        if get_okp(a) and get_okp(b):
            return True
    return False

def is_vc_non_two_okp(n, adj):
    if is_two_okp(n, adj):
        return False
    for v in range(n):
        sub_adj = []
        mapping = [i for i in range(n) if i != v]
        for u in mapping:
            m = 0
            for idx, w in enumerate(mapping):
                if (adj[u] >> w) & 1:
                    m |= (1 << idx)
            sub_adj.append(m)
        if not is_two_okp(n - 1, sub_adj):
            return False
    return True

def alpha_digraph(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    best = 0
    for mask in range(1, 1 << n):
        if mask.bit_count() <= best:
            continue
        ok = True
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if undir[u] & mask:
                ok = False
                break
            m ^= lb
        if ok:
            best = mask.bit_count()
    return best

def is_sc(n, adj):
    for s in range(n):
        vis = 1 << s
        stack = [s]
        while stack:
            u = stack.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                stack.append(v)
                nxt ^= lb
        if vis != (1 << n) - 1:
            return False
    return True

def find_N7_star():
    c7 = [0] * 7
    for i in range(7):
        c7[i] |= (1 << ((i + 1) % 7)) | (1 << ((i + 2) % 7))
    print("C7(1,2) is_two_okp:", is_two_okp(7, c7), "alpha:", alpha_digraph(7, c7))
    rng = random.Random(123)
    for _ in range(3000):
        t = [0] * 7
        for i in range(7):
            for j in range(i + 1, 7):
                if rng.random() < 0.5:
                    t[i] |= (1 << j)
                else:
                    t[j] |= (1 << i)
        if is_two_okp(7, t):
            continue
        for i in range(7):
            for j in range(7):
                if (t[i] >> j) & 1:
                    t2 = list(t)
                    t2[i] &= ~(1 << j)
                    if not is_two_okp(7, t2):
                        print("FOUND N7*!", t2, "alpha:", alpha_digraph(7, t2), "d+:", [bin(x).count('1') for x in t2])
                        return t2
    return None

N7 = find_N7_star()

if N7 is not None:
    rng = random.Random(42)
    non_edges = []
    for i in range(7):
        for j in range(i + 1, 7):
            if not ((N7[i] >> j) & 1) and not ((N7[j] >> i) & 1):
                non_edges.append((i, j))
    print("N7* non-edges:", non_edges)
    digon_breaks_N7 = []
    for a in range(7):
        for b in range(7):
            if (N7[a] >> b) & 1:
                t2 = list(N7)
                t2[b] |= (1 << a)
                if is_two_okp(7, t2):
                    digon_breaks_N7.append((a, b))
    print("Single digon arcs making N7* Two-OKP:", len(digon_breaks_N7))
    found_gap = False
    for trial in range(2000):
        out_v = rng.randrange(7)
        adj_p = list(N7) + [1 << out_v]
        for u in range(7):
            if u == out_v:
                continue
            if rng.random() < 0.7:
                adj_p[u] |= (1 << 7)
        if alpha_digraph(8, adj_p) != 2 or not is_sc(8, adj_p):
            continue
        in_7 = [u for u in range(7) if (adj_p[u] >> 7) & 1]
        if not in_7:
            continue
        for w in in_7[:3]:
            adj_d = list(adj_p)
            adj_d[7] |= (1 << w)
            for a, b in digon_breaks_N7[:8]:
                adj_d2 = list(adj_d)
                adj_d2[b] |= (1 << a)
                if is_vc_non_two_okp(8, adj_d2):
                    dplus_D = [bin(x).count('1') for x in adj_d2]
                    dplus_Dp = [bin(x).count('1') for x in adj_p]
                    print("FOUND GAP WITNESS (D vc non-Two-OKP -> D' NOT vc, delta+(D')=1)!")
                    print("  D  :", adj_d2, "d+:", dplus_D, "alpha:", alpha_digraph(8, adj_d2))
                    print("  D' :", adj_p, "d+:", dplus_Dp, "alpha:", alpha_digraph(8, adj_p))
                    print("  D' is_two_okp:", is_two_okp(8, adj_p), "is_vc_non_two_okp:", is_vc_non_two_okp(8, adj_p))
                    found_gap = True
                    break
            if found_gap:
                break
        if found_gap:
            break
    if not found_gap:
        print("No gap witness found in 2000 random trials.")
