from fractions import Fraction

def check_witness(name, n, arcs, w_ints):
    outm = [0]*n
    inm = [0]*n
    for u, v in arcs:
        assert u != v
        outm[u] |= (1 << v)
        inm[v] |= (1 << u)
    full = (1 << n) - 1
    def cl(S):
        r = S
        for i in range(n):
            if (S >> i) & 1: r |= outm[i]
        return r
    def r2(S): return cl(cl(S))
    # Check SC
    for start in range(n):
        vis = 1 << start
        q = [start]
        while q:
            u = q.pop()
            for v in range(n):
                if ((outm[u] >> v) & 1) and not ((vis >> v) & 1):
                    vis |= (1 << v); q.append(v)
        assert vis == full, f"{name}: not SC"
    # Check alpha <= 2
    adj = [outm[i] | inm[i] | (1 << i) for i in range(n)]
    iset = [1 << i for i in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if not ((adj[i] >> j) & 1):
                iset.append((1 << i) | (1 << j))
                for k in range(j+1, n):
                    assert ((adj[i] >> k) & 1) or ((adj[j] >> k) & 1), f"{name}: alpha >= 3"
    W = sum(w_ints)
    w = [Fraction(x, W) for x in w_ints]
    assert all(x > 0 for x in w), f"{name}: not strictly positive"
    # Check STRICT Heavy-IS-free
    min_his_margin = None
    for S in iset:
        op = cl(S) & ~S
        ws = sum(w[i] for i in range(n) if (S >> i) & 1)
        wn = sum(w[i] for i in range(n) if (op >> i) & 1)
        margin = wn - ws
        assert margin > 0, f"{name}: HIS violated at {[i for i in range(n) if (S>>i)&1]}: {ws} >= {wn}"
        if min_his_margin is None or margin < min_his_margin:
            min_his_margin = margin
    # Find lex-max I*
    best_key = None
    Istar = None
    for I in iset:
        cI = cl(I)
        key = (sum(w[i] for i in range(n) if (cI >> i) & 1), cI.bit_count())
        if best_key is None or key > best_key:
            best_key = key; Istar = I
    B = full & ~r2(Istar)
    assert B != 0, f"{name}: I* is a QK!"
    qks = [S for S in iset if r2(S) == full]
    qks1 = [Q for Q in qks if Q.bit_count() == 1]
    bhit = [Q for Q in qks if Q & B]
    phi_1qk = max((sum(w[i] for i in range(n) if (cl(Q) >> i) & 1) for Q in qks1), default=Fraction(0))
    bhit_val = max((sum(w[i] for i in range(n) if (cl(Q) >> i) & 1) for Q in bhit), default=Fraction(0))
    max_qk = max(sum(w[i] for i in range(n) if (cl(Q) >> i) & 1) for Q in qks)
    print(f"=== {name} (n={n}, W={W}) ===")
    print(f"  SC=True, alpha=2, w>0, STRICT HIS min margin = {min_his_margin} ({float(min_his_margin):.6f})")
    print(f"  Lex-max I* = {[i for i in range(n) if (Istar>>i)&1]}, w(N+[I*]) = {best_key[0]} ({float(best_key[0]):.6f}), B(I*) = {[i for i in range(n) if (B>>i)&1]}")
    print(f"  Phi_1QK = {phi_1qk} ({float(phi_1qk):.6f}), B(I*)_hit = {bhit_val} ({float(bhit_val):.6f}), max(Phi_1QK, B(I*)_hit) = {max(phi_1qk, bhit_val)} ({float(max(phi_1qk, bhit_val)):.6f})")
    print(f"  Plain WLQK (max_QK) = {max_qk} ({float(max_qk):.6f})")
    print(f"  1-QKs: {[( [i for i in range(n) if (Q>>i)&1], sum(w[i] for i in range(n) if (cl(Q)>>i)&1) ) for Q in qks1]}")
    print(f"  B-hit QKs: {[( [i for i in range(n) if (Q>>i)&1], sum(w[i] for i in range(n) if (cl(Q)>>i)&1) ) for Q in bhit]}")
    win_qks = [( [i for i in range(n) if (Q>>i)&1], sum(w[i] for i in range(n) if (cl(Q)>>i)&1) ) for Q in qks if sum(w[i] for i in range(n) if (cl(Q)>>i)&1) >= Fraction(1,2)]
    print(f"  Winning >=1/2 QKs ({len(win_qks)}): {[(q, float(v)) for q, v in win_qks]}")

arcs1 = [(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,9),(2,0),(2,6),(3,1),(3,2),(3,4),(3,5),(3,6),(3,8),(3,9),(4,1),(4,5),(4,6),(4,8),(4,9),(5,2),(5,4),(5,8),(5,9),(6,0),(6,5),(6,9),(7,3),(7,4),(7,5),(8,5),(8,6),(8,7),(9,6),(9,7),(9,8)]
w1 = [4, 1, 1, 1, 4, 1, 2493, 5, 2497, 4993] # sum = 10000
check_witness("W10_HIS_Bhit", 10, arcs1, w1)

arcs2 = [(0,4),(0,8),(1,2),(1,4),(1,5),(1,7),(1,9),(2,0),(2,6),(3,1),(3,2),(3,4),(3,5),(3,6),(3,9),(4,1),(4,6),(4,8),(4,9),(5,2),(5,4),(5,8),(5,9),(6,0),(6,5),(6,9),(7,3),(7,4),(7,5),(8,5),(8,6),(8,7),(9,6),(9,7),(9,8)]
w2 = [1112, 1, 1, 1, 4, 1108, 1111, 1112, 3329, 2221] # sum = 10000
check_witness("W10_HIS_PhiBhit", 10, arcs2, w2)
