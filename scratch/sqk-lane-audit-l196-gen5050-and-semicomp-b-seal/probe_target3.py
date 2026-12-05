from fractions import Fraction
from itertools import combinations
import random

def max_sf(n, in_mask, S):
    while True:
        drop = 0
        for u in range(n):
            if (S >> u) & 1:
                if (in_mask[u] & S) == 0:
                    drop |= (1 << u)
        if not drop:
            return S
        S &= ~drop

def has_gen5050(n, out_mask, in_mask):
    allm = (1 << n) - 1
    adj = [out_mask[i] | in_mask[i] | (1 << i) for i in range(n)]
    cands = []
    def dfs(idx, A, forb):
        if A:
            Np = A; Nm = 0
            for u in range(n):
                if (A >> u) & 1:
                    Np |= out_mask[u]; Nm |= in_mask[u]
            N2 = Np
            for u in range(n):
                if ((Np & ~A) >> u) & 1:
                    N2 |= out_mask[u]
            N_A = Np | Nm
            req = allm & ~N2
            allowed = allm & ~N_A
            if (req & allowed) == req:
                Hmax = max_sf(n, in_mask, allowed)
                if (req & Hmax) == req:
                    cands.append((A, N_A, Np, req, Hmax))
        for v in range(idx, n):
            if not ((forb >> v) & 1):
                dfs(v + 1, A | (1 << v), forb | adj[v])
    dfs(0, 0, 0)
    for i in range(len(cands)):
        A1, NA1, Np1, req1, Hmax1 = cands[i]
        for j in range(i + 1, len(cands)):
            A2, NA2, Np2, req2, Hmax2 = cands[j]
            if A1 & A2: continue
            uncov = allm & ~(Np1 | Np2)
            if (uncov & Hmax1 & Hmax2) != uncov: continue
            if (req1 & A2) or (req2 & A1): continue
            H1 = max_sf(n, in_mask, (allm & ~NA1) & ~A2) if (Hmax1 & A2) else Hmax1
            if (req1 & H1) != req1 or (uncov & H1) != uncov: continue
            H2 = max_sf(n, in_mask, (allm & ~NA2) & ~A1) if (Hmax2 & A1) else Hmax2
            if (req2 & H2) != req2 or (uncov & H2) != uncov: continue
            return True, (A1, H1, A2, H2)
    return False, None

def make_P7_plus_digon():
    n = 8
    out_m = [0]*n; in_m = [0]*n
    def add(u, v): out_m[u] |= (1<<v); in_m[v] |= (1<<u)
    for u in range(7):
        for d in (1, 2, 4):
            add(u, (u + d) % 7)
    add(0, 7); add(7, 0)
    return n, out_m, in_m

n, om, im = make_P7_plus_digon()
ok, wit = has_gen5050(n, om, im)
print(f"P_7 + (0 <-> 7) [SC, d^-(7)=1, Delta^-=4]: has_gen5050 = {ok}, wit={wit}")

w = [9, 5, 7, 3, 4, 1, 2]
print("\n=== Analyzing W7_K2K1_15_31 (w=[9,5,7,3,4,1,2], sum=31, target <= 15) ===")
def solve_w7():
    sols = []
    for mask_0 in range(16):
        w0 = 9 + sum(w[3+i] for i in range(4) if (mask_0 >> i) & 1)
        if w0 > 15: continue
        for mask_1 in range(16):
            w1 = 5 + 7 + sum(w[3+i] for i in range(4) if (mask_1 >> i) & 1)
            if w1 > 15: continue
            for mask_2 in range(16):
                w2 = 7 + sum(w[3+i] for i in range(4) if (mask_2 >> i) & 1)
                if w2 > 15: continue
                base = []
                ok = True
                for i in range(4):
                    b = w[3+i]
                    if not ((mask_0 >> i) & 1): b += 9
                    if not ((mask_1 >> i) & 1): b += 5
                    if not ((mask_2 >> i) & 1): b += 7
                    if b > 15: ok = False; break
                    base.append(b)
                if not ok: continue
                pairs4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
                for tmask in range(64):
                    tot = list(base)
                    for idx, (a, b) in enumerate(pairs4):
                        if (tmask >> idx) & 1: tot[a] += w[3+b]
                        else: tot[b] += w[3+a]
                    if all(t <= 15 for t in tot):
                        sols.append((mask_0, mask_1, mask_2, tmask, [w0, w1, w2] + tot))
                        if len(sols) >= 3:
                            return sols
    return sols

sols = solve_w7()
print(f"Found {len(sols)} exact W7_K2K1_15_31 realizations!")
if sols:
    m0, m1, m2, tm, covs = sols[0]
    print(f"  First realization: covs={covs}")
    adj = [set() for _ in range(7)]
    adj[1].add(2)
    for i in range(4):
        if (m0 >> i) & 1: adj[0].add(3+i)
        else: adj[3+i].add(0)
        if (m1 >> i) & 1: adj[1].add(3+i)
        else: adj[3+i].add(1)
        if (m2 >> i) & 1: adj[2].add(3+i)
        else: adj[3+i].add(2)
    pairs4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    for idx, (a, b) in enumerate(pairs4):
        if (tm >> idx) & 1: adj[3+a].add(3+b)
        else: adj[3+b].add(3+a)
    for u in range(7):
        print(f"  {u} (w={w[u]}): -> {sorted(adj[u])}, w(N^+[u])={w[u]+sum(w[v] for v in adj[u])}")
    for u in range(7):
        r1 = {u} | adj[u]
        r2 = set(r1)
        for v in r1: r2 |= adj[v]
        U_u = set(range(7)) - r2
        print(f"  In W7 alone, U({u}) = {U_u}")
