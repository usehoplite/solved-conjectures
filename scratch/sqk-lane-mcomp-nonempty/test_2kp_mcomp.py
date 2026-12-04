import random

def find_ok(n, out, sub):
    # Greedy / exact out-kernel for acyclic/OKP sub
    # For testing on 2-acyclic (2-KP): sub is acyclic, so greedy topological order gives unique out-kernel!
    sub = set(sub)
    # Compute in-degrees inside sub
    indeg = {v: len({u for u in sub if v in out[u]}) for v in sub}
    K = set()
    rem = set(sub)
    while rem:
        srcs = [v for v in rem if all(u not in rem for u in range(n) if v in out[u])]
        if not srcs:
            return None
        v = srcs[0]
        K.add(v)
        rem -= ({v} | (out[v] & rem))
    return K

def is_qk(n, out, sub, Q):
    sub = set(sub)
    for u in Q:
        for v in Q:
            if u != v and v in out[u]:
                return False
    cov = set(Q)
    for u in Q:
        o1 = out[u] & sub
        cov |= o1
        for w in o1:
            cov |= (out[w] & sub)
    return cov == sub

random.seed(42)
both_empty = 0
verified_mcomp = 0
trials = 5000

for t in range(trials):
    n = random.randint(6, 14)
    k = n // 2
    A1 = set(range(k))
    A2 = set(range(k, n))
    out = [set() for _ in range(n)]
    # Make A1 and A2 acyclic (so OKP!)
    p_in = random.uniform(0.2, 0.8)
    p_cross = random.uniform(0.2, 0.8)
    for i in range(k):
        for j in range(i+1, k):
            if random.random() < p_in: out[i].add(j)
    for i in range(k, n):
        for j in range(i+1, n):
            if random.random() < p_in: out[i].add(j)
    # Cross arcs (including digons!)
    for i in A1:
        for j in A2:
            r = random.random()
            if r < p_cross * 0.4: out[i].add(j)
            elif r < p_cross * 0.8: out[j].add(i)
            elif r < p_cross: out[i].add(j); out[j].add(i)

    def run_dir(X, Y):
        K1 = find_ok(n, out, X)
        npK1 = set(K1)
        for x in K1: npK1 |= out[x]
        R2 = Y - npK1
        K2 = find_ok(n, out, R2)
        K1p = {x for x in K1 if all(x not in out[y] for y in K2)}
        return K1, K2, K1p

    K1, K2, K1p = run_dir(A1, A2)
    tK2, tK1, tK2p = run_dir(A2, A1)
    if K1p:
        Q = K2 | K1p
        u = next(iter(K1p))
        inn_u = {v for v in range(n) if u in out[v]}
        Mu = set(range(n)) - ({u} | out[u] | inn_u)
        assert is_qk(n, out, set(range(n)), Q)
        assert is_qk(n, out, Mu, Q - {u})
        verified_mcomp += 1
    elif tK2p:
        Q = tK1 | tK2p
        u = next(iter(tK2p))
        inn_u = {v for v in range(n) if u in out[v]}
        Mu = set(range(n)) - ({u} | out[u] | inn_u)
        assert is_qk(n, out, set(range(n)), Q)
        assert is_qk(n, out, Mu, Q - {u})
        verified_mcomp += 1
    else:
        both_empty += 1
        if both_empty == 1:
            print("BOTH EMPTY EXAMPLE! n=", n, "A1=", A1, "A2=", A2)
            print("K1=", K1, "K2=", K2, "tK2=", tK2, "tK1=", tK1)
            print("out=", [sorted(s) for s in out])

print(f"Trials={trials}, verified_mcomp={verified_mcomp}, both_empty={both_empty}")
