import random
from fractions import Fraction
from probe_all import all_qks, has_strong_p, exact_fsp_lp

def has_out_kernel(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    if not verts:
        return True
    in_sub = [0] * n
    for u in verts:
        for v in verts:
            if (adj[u] >> v) & 1:
                in_sub[v] |= (1 << u)
    def bt(idx, chosen, forb):
        if idx == len(verts):
            cov = chosen
            m = chosen
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                cov |= (adj[u] & mask)
                m ^= lb
            return cov == mask
        v = verts[idx]
        if not ((forb >> v) & 1):
            if bt(idx + 1, chosen | (1 << v), forb | (adj[v] & mask) | in_sub[v]):
                return True
        return bt(idx + 1, chosen, forb)
    return bt(0, 0, 0)

def is_bipartite(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    col = {}
    for s in verts:
        if s in col:
            continue
        col[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            for v in verts:
                if u == v:
                    continue
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    if v in col:
                        if col[v] == col[u]:
                            return False
                    else:
                        col[v] = 1 - col[u]
                        stack.append(v)
    return True

def is_independent(n, adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return True

def all_indep_sets(n, adj):
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    res = []
    def bt(idx, mask, forb):
        if idx == n:
            res.append(mask)
            return
        bt(idx + 1, mask, forb)
        if not ((forb >> idx) & 1):
            bt(idx + 1, mask | (1 << idx), forb | adj[idx] | in_adj[idx])
    bt(0, 0, 0)
    return res

def n_plus_closed(n, adj, mask):
    res = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        res |= adj[u]
        m ^= lb
    return res

def classify_hierarchy(n, adj):
    full = (1 << n) - 1
    in_ok = has_out_kernel(n, adj, full)
    indeps = all_indep_sets(n, adj)
    in_i_ok = False
    in_2c = False
    in_2a = False
    for K in indeps:
        rem = full ^ n_plus_closed(n, adj, K)
        if is_independent(n, adj, rem):
            in_i_ok = True
        if is_bipartite(n, adj, rem):
            in_2c = True
        if has_out_kernel(n, adj, rem):
            in_2a = True
    # 2B: exists V1 subset V such that D[V1] and D[V\V1] both have out-kernels
    in_2b = in_2a
    if not in_2b:
        for V1 in range(1, full):
            V2 = full ^ V1
            if V1 > V2:
                continue
            if has_out_kernel(n, adj, V1) and has_out_kernel(n, adj, V2):
                in_2b = True
                break
    return in_ok, in_i_ok, in_2c, in_2a, in_2b

def main():
    # 1. Check 9v_2A_CE hierarchy membership
    adj9 = [14, 168, 98, 292, 1, 449, 283, 93, 135]
    print("9v_2A_CE (OK, I+OK, 2C, 2A, 2B):", classify_hierarchy(9, adj9))

    # 2. Check P_7 hierarchy membership
    p7 = [0] * 7
    for i in range(7):
        for d in (1, 2, 4):
            p7[i] |= (1 << ((i + d) % 7))
    print("P_7 (OK, I+OK, 2C, 2A, 2B):", classify_hierarchy(7, p7))

    # 3. Find smallest witness in 2B \ 2A!
    # Try 8-vertex or 7-vertex digraphs: e.g. two C_3's? No, C_3 has no OK.
    # In 2B \ 2A: V = V1 u V2 where V1, V2 have OKs K1, K2, but for EVERY K, V \ N^+[K] has NO OK!
    # Take K1={0}, M1={1,2,3}, K2={4}, M2={5,6,7} with 0->{1,2,3}, 4->{5,6,7} AND arcs 0->4?
    # Actually try random 8v, 9v digraphs with V1={0..3} (0->1,2,3) and V2={4..7} (4->5,6,7) where {1,2,3}=C_3, {5,6,7}=C_3!
    rng = random.Random(270)
    witness_2b_not_2a = None
    for n in (7, 8, 9):
        for trial in range(400):
            adj = [0] * n
            # make V1 = {0..n//2-1} with 0 -> rest, V2 = {n//2..n-1} with (n//2) -> rest
            s = n // 2
            for v in range(1, s):
                adj[0] |= (1 << v)
            for v in range(s + 1, n):
                adj[s] |= (1 << v)
            # random oriented arcs elsewhere (avoiding 0 <- rest? no, just oriented)
            for u in range(n):
                for v in range(u + 1, n):
                    if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                        continue
                    if rng.random() < 0.85:
                        if rng.random() < 0.5:
                            adj[u] |= (1 << v)
                        else:
                            adj[v] |= (1 << u)
            # check SF
            if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
                continue
            ok, iok, c2c, c2a, c2b = classify_hierarchy(n, adj)
            if c2b and not c2a:
                witness_2b_not_2a = (n, adj)
                print(f"Found 2B \\ 2A witness at n={n}: adj={adj}")
                break
        if witness_2b_not_2a:
            break

    # 4. Test n=9, alpha=4 Split-Semicomplete (|I|=4, |S|=5 with S = C_5^+ regular 5-tournament or (1,2,2,2,3))
    # Wait: test BOTH Strong-P and exact Fraction FSP on 100 adversarial instances!
    c5_plus = [0] * 5
    for i in range(5):
        c5_plus[i] |= (1 << ((i + 1) % 5)) | (1 << ((i + 2) % 5))
    sp_fails = 0
    fsp_fails = 0
    min_t = Fraction(1)
    for trial in range(100):
        adj = [c5_plus[i] for i in range(5)] + [0, 0, 0, 0]
        for s in range(5):
            for i in range(5, 9):
                r = rng.random()
                if r < 0.45:
                    adj[s] |= (1 << i)
                elif r < 0.90:
                    adj[i] |= (1 << s)
        for i in range(5, 9):
            if not any((adj[s] >> i) & 1 for s in range(5)):
                adj[rng.randint(0, 4)] |= (1 << i)
        qks = all_qks(9, adj)
        if not has_strong_p(9, adj, qks):
            sp_fails += 1
        t, _ = exact_fsp_lp(9, qks, enforce_size=True)
        if t < min_t:
            min_t = t
        if t < Fraction(1, 2):
            fsp_fails += 1
    print(f"n=9 alpha=4 Split-Semicomplete (S=C5+): Strong-P fails={sp_fails}/100, FSP fails={fsp_fails}/100, min t*={min_t}")

if __name__ == "__main__":
    main()
