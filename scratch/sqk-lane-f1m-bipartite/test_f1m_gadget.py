from fractions import Fraction

def build_out2(n, out):
    out2 = [0]*n
    for v in range(n):
        c = (1 << v) | out[v]
        m = out[v]
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            c |= out[u]
        out2[v] = c
    return out2

def enum_qks_induced(n, out, inn, sub):
    verts = [v for v in range(n) if (sub >> v) & 1]
    k = len(verts)
    if k == 0:
        return [0]
    adj = [0]*k
    sub_out2 = [0]*k
    for i, u in enumerate(verts):
        o = out[u] & sub
        o2 = (1 << u) | o
        m = o
        while m:
            lsb = m & -m
            w = lsb.bit_length() - 1
            m ^= lsb
            o2 |= (out[w] & sub)
        sub_out2[i] = o2
        nb = (out[u] | inn[u]) & sub
        for j, v in enumerate(verts):
            if (nb >> v) & 1:
                adj[i] |= (1 << j)
    suf = [0]*(k+1)
    for i in range(k-1, -1, -1):
        suf[i] = suf[i+1] | sub_out2[i]
    res = []
    def dfs(idx, cur, cov, forb):
        if (cov | suf[idx]) != sub:
            return
        if idx == k:
            if cov == sub:
                res.append(cur)
            return
        if not ((forb >> idx) & 1):
            dfs(idx+1, cur | (1 << verts[idx]), cov | sub_out2[idx], forb | adj[idx])
        dfs(idx+1, cur, cov, forb)
    dfs(0, 0, 0, 0)
    return res

def compute_F1M(n, out, inn):
    out2 = build_out2(n, out)
    all_m = (1 << n) - 1
    f1m = set()
    by_v = {}
    for v in range(n):
        M = all_m & ~((1 << v) | out[v] | inn[v])
        qvs = enum_qks_induced(n, out, inn, M)
        good = []
        for qv in qvs:
            cov = out2[v]
            m = qv
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                m ^= lsb
                cov |= out2[u]
            if cov == all_m:
                Q = (1 << v) | qv
                f1m.add(Q)
                good.append(Q)
        by_v[v] = good
    return sorted(f1m), by_v

def test_block_C3(B, mode):
    n = 3 * B
    out = [0]*n
    inn = [0]*n
    def add(u, v):
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    for b in range(B):
        for r in range(3):
            add(3*b + r, 3*b + (r+1)%3)
    for b in range(B):
        bp = (b + 1) % B
        if mode == "matching":
            for r in range(3):
                add(3*bp + r, 3*b + r)
        elif mode == "all":
            for r in range(3):
                for s in range(3):
                    add(3*bp + r, 3*b + s)
        elif mode == "two":
            for r in range(3):
                add(3*bp + r, 3*b + r)
                add(3*bp + r, 3*b + (r+1)%3)
        elif mode == "alt_match_all":
            # B_{b+1} -> B_b is matching if b%2==0 else all!
            if b % 2 == 0:
                for r in range(3):
                    add(3*bp + r, 3*b + r)
            else:
                for r in range(3):
                    for s in range(3):
                        add(3*bp + r, 3*b + s)
    f1m, by_v = compute_F1M(n, out, inn)
    allq = enum_qks_induced(n, out, inn, (1<<n)-1)
    print(f"B={B} (n={n}) mode={mode}: |Q(D)|={len(allq)}, |F_1^M(D)|={len(f1m)}")
    if len(f1m) == 0:
        print("  !!! EMPTY F_1^M(D) FOUND !!!")
    elif len(f1m) < len(allq):
        # Check uniform weight!
        mx = 0
        for Q in f1m:
            c = Q
            for v in range(n):
                if (Q >> v) & 1:
                    c |= out[v]
            mx = max(mx, c.bit_count())
        rhs = Fraction(1, 2) + Fraction(1, 2*n)
        print(f"  uniform cov={Fraction(mx, n)} vs rhs={rhs} (diff={Fraction(mx, n) - rhs})")

for B in [4, 5]:
    for mode in ["matching", "two", "all", "alt_match_all"]:
        test_block_C3(B, mode)
