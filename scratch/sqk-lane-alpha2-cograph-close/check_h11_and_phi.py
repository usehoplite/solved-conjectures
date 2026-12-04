import random

n = 11
w = [23, 30, 9, 15, 56, 5, 61, 30, 29, 23, 1]
arcs = [(0,6),(0,7),(0,9),(1,2),(1,4),(1,5),(1,7),(1,9),(2,5),(2,10),(3,0),(3,5),(3,6),(3,8),(4,2),(4,3),(4,8),(4,9),(5,0),(5,6),(5,10),(6,1),(6,7),(6,9),(6,10),(7,2),(7,4),(7,5),(7,8),(8,0),(8,6),(8,9),(9,3),(9,10),(10,0),(10,1),(10,4),(10,7)]
out = [0]*n; und = [0]*n
for u, v in arcs:
    out[u] |= 1<<v; und[u] |= 1<<v; und[v] |= 1<<u

def trace_peel(A, label):
    print(f"Peeling A={[i for i in range(n) if (A>>i)&1]} ({label}):")
    rem = A
    I = 0
    while rem:
        cands = []
        for v in range(n):
            if not ((rem >> v) & 1): continue
            w_out = sum(w[u] for u in range(n) if (((out[v] | (1 << v)) & rem) >> u) & 1)
            w_in = sum(w[u] for u in range(n) if ((((und[v] & ~out[v]) | (1 << v)) & rem) >> u) & 1)
            diff = w_out - w_in
            cands.append((diff, v, w_out, w_in))
        cands.sort()
        pos = [c for c in cands if c[0] >= 0]
        print(f"  rem={[i for i in range(n) if (rem>>i)&1]} -> all diffs={[(v,d) for d,v,_,_ in cands]}, min>=0={pos[0]}")
        best_v = pos[0][1]
        I |= 1 << best_v
        rem &= ~(und[best_v] | (1 << best_v))
    print(f"  => I_A={[i for i in range(n) if (I>>i)&1]}")

# Unique minA==maxA at each step of {4} -> {10} -> {2,3} -> {4}:
for S_list, A_list in [([4], [0,1,5,6,7,10]), ([10], [2,3,5,6,8,9]), ([2,3], [4])]:
    A = sum(1<<v for v in A_list)
    trace_peel(A, f"from S={S_list}")

# Test Phi(a,k) vs {r} on R bowtie (A u K)
rng = random.Random(20261205)
phi_and_r_fail = 0
phi_only_fail = 0
for t in range(5000):
    na = rng.randint(2, 6); nk = rng.randint(2, 6); nr = rng.randint(1, 5)
    N = na + nk + nr
    o = [0]*N; u = [0]*N
    def add(x, y):
        o[x] |= 1<<y; u[x] |= 1<<y; u[y] |= 1<<x
    for i in range(na):
        for j in range(i+1, na):
            if rng.random() < 0.5: add(i, j)
            else: add(j, i)
    for i in range(na, na+nk):
        for j in range(i+1, na+nk):
            if rng.random() < 0.5: add(i, j)
            else: add(j, i)
    for i in range(na+nk, N):
        for j in range(i+1, N):
            if rng.random() < 0.5: add(i, j)
            else: add(j, i)
    for r in range(na+nk, N):
        for x in range(na+nk):
            if rng.random() < 0.5: add(r, x)
            else: add(x, r)
    wt = [rng.randint(1, 50) for _ in range(N)]
    wA = sum(wt[:na]); wK = sum(wt[na:na+nk]); wR = sum(wt[na+nk:])
    wV = wA + wK + wR
    if wA + wK <= wV / 2: continue
    # Find Phi maximizer
    best_phi = -1; best_ak = None
    for a in range(na):
        for k in range(na, na+nk):
            C = (1<<a) | (1<<k) | o[a] | o[k]
            cA = sum(wt[i] for i in range(na) if (C>>i)&1)
            cK = sum(wt[i] for i in range(na, na+nk) if (C>>i)&1)
            cR = sum(wt[i] for i in range(na+nk, N) if (C>>i)&1)
            phi = 2*cA + 2*cK + cR
            if phi > best_phi:
                best_phi = phi; best_ak = (cA, cK, cR)
    cA, cK, cR = best_ak
    assert 2*cA + cR >= wA and 2*cK + cR >= wK
    phi_ok = (2*(cA + cK + cR) >= wV)
    if not phi_ok:
        phi_only_fail += 1
        r_ok = False
        for r in range(na+nk, N):
            C = (1<<r) | o[r]
            rcA = sum(wt[i] for i in range(na) if (C>>i)&1)
            rcK = sum(wt[i] for i in range(na, na+nk) if (C>>i)&1)
            rcR = sum(wt[i] for i in range(na+nk, N) if (C>>i)&1)
            if 2*(rcA + rcK + rcR) >= wV and 2*rcA + rcR >= wA and 2*rcK + rcR >= wK:
                r_ok = True; break
        if not r_ok:
            phi_and_r_fail += 1
print(f"\n[R bowtie (A u K)] phi_only_fail={phi_only_fail}, phi_and_r_fail={phi_and_r_fail}")
