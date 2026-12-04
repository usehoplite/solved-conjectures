import random

def find_ok(n, out, sub):
    sub = set(sub)
    K = set()
    rem = set(sub)
    while rem:
        srcs = [v for v in rem if all(u not in rem for u in range(n) if v in out[u])]
        if not srcs: return None
        v = srcs[0]
        K.add(v)
        rem -= ({v} | (out[v] & rem))
    return K

def is_qk(n, out, sub, Q):
    sub = set(sub)
    for u in Q:
        for v in Q:
            if u != v and v in out[u]: return False
    cov = set(Q)
    for u in Q:
        o1 = out[u] & sub
        cov |= o1
        for w in o1: cov |= (out[w] & sub)
    return cov == sub

random.seed(42)
both_empty = 0
k2_not_mcomp = 0
both_not_mcomp = 0
k2_size_gt1 = 0
both_size_gt1 = 0

for t in range(5000):
    n = random.randint(6, 14)
    k = n // 2
    A1 = set(range(k))
    A2 = set(range(k, n))
    out = [set() for _ in range(n)]
    p_in = random.uniform(0.2, 0.8)
    p_cross = random.uniform(0.2, 0.8)
    for i in range(k):
        for j in range(i+1, k):
            if random.random() < p_in: out[i].add(j)
    for i in range(k, n):
        for j in range(i+1, n):
            if random.random() < p_in: out[i].add(j)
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
    if not K1p and not tK2p:
        both_empty += 1
        if len(K2) > 1: k2_size_gt1 += 1
        if len(K2) > 1 and len(tK1) > 1: both_size_gt1 += 1
        # Check if K2 or tK1 is in M-Completion (or if |K2|==1 -> B(u)==empty -> u has M-Comp!)
        def in_mcomp_or_king(Q):
            if len(Q) == 1: return True # 1-vertex king -> B(u)=empty -> valid M-Comp!
            for u in Q:
                inn_u = {v for v in range(n) if u in out[v]}
                Mu = set(range(n)) - ({u} | out[u] | inn_u)
                if is_qk(n, out, Mu, Q - {u}): return True
            return False
        ok1 = in_mcomp_or_king(K2)
        ok2 = in_mcomp_or_king(tK1)
        if not ok1: k2_not_mcomp += 1
        if not ok1 and not ok2:
            both_not_mcomp += 1
            if both_not_mcomp == 1:
                print("BOTH NOT MCOMP! n=", n, "K2=", K2, "tK1=", tK1)

print(f"both_empty={both_empty}, k2_size_gt1={k2_size_gt1}, both_size_gt1={both_size_gt1}, k2_not_mcomp={k2_not_mcomp}, both_not_mcomp={both_not_mcomp}")
