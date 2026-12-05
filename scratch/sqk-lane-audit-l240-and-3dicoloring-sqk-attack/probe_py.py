def dag_out_kernel(n, out, in_, mask):
    rem = mask
    K = 0
    while rem:
        srcs = 0
        m = rem
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (in_[v] & rem) == 0:
                srcs |= 1 << v
        assert srcs != 0, "not acyclic!"
        K |= srcs
        dom = srcs
        m = srcs
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            dom |= (out[v] & rem)
        rem &= ~dom
    return K

def run_thm3A(n, out, in_, V):
    V = list(V)
    k = len(V)
    changed = True
    while changed:
        changed = False
        for i in range(k - 1):
            m = V[i]
            while m:
                v = (m & -m).bit_length() - 1
                m &= m - 1
                if (in_[v] & V[k-1]) == 0:
                    V[i] &= ~(1 << v)
                    V[k-1] |= (1 << v)
                    changed = True
    steps = 0
    while True:
        U = 0
        for i in range(k-1): U |= V[i]
        Kk = dag_out_kernel(n, out, in_, V[k-1])
        U_out = U
        m = U
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            U_out |= out[v]
        X = V[k-1] & ~U_out
        srcX = 0
        m = X
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if (in_[v] & X) == 0:
                srcX |= 1 << v
        P = Kk & srcX
        if P == 0:
            return Kk, U | (X & ~Kk), steps
        cum = V[k-1]
        S = [0]*(k-1)
        for i in range(k-1):
            mi = V[i]
            while mi:
                v = (mi & -mi).bit_length() - 1
                mi &= mi - 1
                if ((in_[v] & cum) & ~P) == 0:
                    S[i] |= 1 << v
            cum |= S[i]
        allS = 0
        for i in range(k-1):
            V[i] &= ~S[i]
            allS |= S[i]
        V[0] |= P
        V[k-1] = (V[k-1] & ~P) | allS
        steps += 1

def has_kernel(n, out, in_, mask):
    verts = [i for i in range(n) if (mask >> i) & 1]
    def dfs(idx, forb, cov):
        if cov == mask: return True
        if idx == len(verts): return False
        v = verts[idx]
        if not ((forb >> v) & 1):
            if dfs(idx+1, forb | (1<<v) | out[v] | in_[v], cov | (1<<v) | (out[v] & mask)):
                return True
        return dfs(idx+1, forb, cov)
    return dfs(0, 0, 0)

for s in [1, 5, 11, 12]:
    n = 15 + 3*s
    out = [0]*n; in_ = [0]*n
    def add(u, v): out[u] |= 1<<v; in_[v] |= 1<<u
    V = [0, 0, 0]
    add(0, 1); add(1, 2); add(2, 0)
    add(1, 0); add(2, 1); add(0, 2)
    add(0, 3); add(1, 3)
    add(1, 4); add(2, 4)
    add(2, 5); add(0, 5)
    V[0] |= (1<<0) | (1<<4)
    V[1] |= (1<<1) | (1<<5)
    V[2] |= (1<<2) | (1<<3)
    for r in range(3):
        a, b, c = 6 + 3*r, 6 + 3*r + 1, 6 + 3*r + 2
        add(a, b); add(b, c); add(c, a)
        add(r, a); add(r, b); add(r, c)
        V[(r+1)%3] |= (1<<a) | (1<<b)
        V[(r+2)%3] |= (1<<c)
    for i in range(s):
        a = 15 + i
        b = 15 + s + i
        c = 15 + 2*s + i
        add(3, a); add(4, b); add(5, c)
        V[1] |= (1<<a); V[2] |= (1<<b); V[0] |= (1<<c)
    assert all(in_[v] != 0 for v in range(n))
    res = []
    for rot in range(3):
        Kk, W, st = run_thm3A(n, out, in_, [V[(rot+1)%3], V[(rot+2)%3], V[rot]])
        res.append((Kk.bit_count(), W.bit_count(), has_kernel(n, out, in_, W), st))
    print(f"s={s} n={n}: {res}")
