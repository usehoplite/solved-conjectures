import itertools
import random

def all_qks(n, out_mask, subset_mask=None):
    """Return list of all quasi-kernels (as bitmasks) of D[subset_mask]."""
    if subset_mask is None:
        subset_mask = (1 << n) - 1
    verts = [v for v in range(n) if (subset_mask >> v) & 1]
    k = len(verts)
    if k == 0:
        return [0]
    # Restricted out-neighborhoods
    sub_out = [out_mask[v] & subset_mask for v in range(n)]
    sub_in = [0] * n
    for u in verts:
        m = sub_out[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            sub_in[w] |= (1 << u)
            m ^= lsb
    # adj[u] = out | in within subset
    adj = [(sub_out[u] | sub_in[u]) for u in range(n)]
    # Precompute 2-step out-neighborhood within subset for each vertex
    reach2 = [0] * n
    for u in verts:
        r1 = (1 << u) | sub_out[u]
        r2 = r1
        m = sub_out[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            r2 |= sub_out[w]
            m ^= lsb
        reach2[u] = r2

    qks = []
    # Backtracking over independent sets with pruning by remaining possible reach2
    # Suffix union of reach2
    suf_reach = [0] * (k + 1)
    for i in range(k - 1, -1, -1):
        suf_reach[i] = suf_reach[i + 1] | reach2[verts[i]]

    def dfs(idx, cur_set, cur_reach, forbidden):
        if cur_reach == subset_mask:
            qks.append(cur_set)
            # Can still add more independent vertices!
        if idx == k:
            return
        if (cur_reach | suf_reach[idx]) != subset_mask:
            return
        v = verts[idx]
        # Branch 1: include v if not forbidden
        if not ((forbidden >> v) & 1):
            dfs(idx + 1, cur_set | (1 << v), cur_reach | reach2[v], forbidden | adj[v] | (1 << v))
        # Branch 2: exclude v
        dfs(idx + 1, cur_set, cur_reach, forbidden)

    dfs(0, 0, 0, 0)
    return qks

def check_f1_vertex(n, out_mask, v):
    """Return list of valid Q in F1(D) generated from vertex v."""
    full = (1 << n) - 1
    in_v = 0
    for u in range(n):
        if (out_mask[u] >> v) & 1:
            in_v |= (1 << u)
    mv = full & ~((1 << v) | out_mask[v] | in_v)
    # Precompute full-graph reach2
    reach2 = [0] * n
    for u in range(n):
        r2 = (1 << u) | out_mask[u]
        m = out_mask[u]
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            r2 |= out_mask[w]
            m ^= lsb
        reach2[u] = r2

    qks_mv = all_qks(n, out_mask, mv)
    valid = []
    rv = reach2[v]
    for q in qks_mv:
        r = rv
        m = q
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            r |= reach2[w]
            m ^= lsb
        if r == full:
            valid.append(q | (1 << v))
    return valid, len(qks_mv)

def closed_out_size(n, out_mask, q):
    cov = q
    m = q
    while m:
        lsb = m & -m
        w = lsb.bit_length() - 1
        cov |= out_mask[w]
        m ^= lsb
    return cov.bit_count()

print("=== Testing ALL circulant digraphs C_n(S) for n = 5..14 ===")
empty_f1 = []
low_val_f1 = []
for n in range(5, 15):
    # To avoid trivial duplicates, test all non-empty subsets S of {1..n-1}
    # For n <= 13, 2^(n-1) <= 4096 is tiny! For n=14, 8192 is fast too if we filter or sample.
    limit = 1 << (n - 1)
    checked = 0
    for mask in range(1, limit):
        # Skip if 0 has out-degree 0 or if M(0) is too large? No, n <= 14 is fast!
        S = [d + 1 for d in range(n - 1) if (mask >> d) & 1]
        # Canonicalize lightly: skip if symmetric complement? No, just run!
        out_mask = [0] * n
        for u in range(n):
            m = 0
            for d in S:
                m |= 1 << ((u + d) % n)
            out_mask[u] = m
        valid, n_qmv = check_f1_vertex(n, out_mask, 0)
        checked += 1
        if not valid:
            empty_f1.append((n, S, n_qmv))
            if len(empty_f1) <= 10:
                print(f"  [EMPTY F1!] C_{n}({S}): |Q(M(0))|={n_qmv}, valid=0!")
        else:
            best_cov = max(closed_out_size(n, out_mask, q) for q in valid)
            if 2 * best_cov < n:
                low_val_f1.append((n, S, best_cov, n))
                if len(low_val_f1) <= 10:
                    print(f"  [VAL(F1) < 1/2!] C_{n}({S}): max|N^+[Q]|={best_cov}/{n}")
    print(f"n={n}: checked {checked} circulants, empty_f1_total={len(empty_f1)}, low_val_total={len(low_val_f1)}")
