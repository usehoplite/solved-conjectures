import sys
sys.path.append("scratch/sqk-lane-seal-almost2okp-3acyclic")
from audit_thm12 import two_set_2okp, is_qk, peel_sf, ok_acyclic

# Test 1: n=11 witness breaking peel_H+ ALONE
# Vertices: 0,1,2,3 (C4: 0->1->2->3->0), 4 (w: 0->4, 1->4, 4->10), 5,6,7,8,9 (S_sink: 10->s), 10 (x)
n = 11
adj = [set() for _ in range(n)]
for u, v in [(0,1),(1,2),(2,3),(3,0),(0,4),(1,4),(4,10),(10,5),(10,6),(10,7),(10,8),(10,9)]:
    adj[u].add(v)
A1 = {0, 2, 4, 5, 6, 7, 8, 9}
A2 = {1, 3}
H = set(range(10))
I_H, S_iso, R_sf = peel_sf(n, adj, H)
Q1, Q2 = two_set_2okp(n, adj, R_sf, A1, A2)
print("n=11 peel_H+: I_H=", I_H, "S_iso=", S_iso, "R_sf=", R_sf)
print("  Q1=", Q1, "is_qk(Q1|S_iso)=", is_qk(n, adj, Q1 | S_iso), "size=", len(Q1 | S_iso))
print("  Q2=", Q2, "is_qk(Q2|S_iso)=", is_qk(n, adj, Q2 | S_iso), "size=", len(Q2 | S_iso))
# Check peel_Rx on n=11:
Rx = H - adj[10]
I_x, S_x, R_x = peel_sf(n, adj, Rx)
Qx1, Qx2 = two_set_2okp(n, adj, R_x, A1, A2)
print("n=11 peel_Rx: Qx1 u {10}=", Qx1 | {10}, "is_qk=", is_qk(n, adj, Qx1 | {10}), "size=", len(Qx1 | {10}))

# Test 2: Can we build n=29 breaking BOTH peel_Rx and peel_H+?!
# Try: R_core = {0, 2, 3, w, 1_1..1_k} + extra arcs so:
# On R_core alone (peel_Rx), BOTH Qx1 and Qx2 hit N-(x)!
# Wait: on R_core, if we use THE SAME (A1, A2) as on R_sf(H) = R_core u {y} u U:
# Let's check if adding y -> {some vertices of R_core} can flip Q1, Q2 from hitting N-(x) to missing N-(x)!
# Suppose in R_core: 0->1_i->2->3->0, 0->w, 1_i->w, w->x, AND 2->x, 3->x? No, if 2->x then Q1={0,2} hits N-(x) in peel_H+ too!
# So we need Q1(R_core) != Q1(R_core u {y} u U) & R_core!
# Let's test random small R_core + y + U + S_sink with y having arcs into R_core!
import random
rng = random.Random(153)
hits = 0
for trial in range(2000):
    k = 6
    # R_core: 0..k+3 (0, 2, 3, w=4, 1_i=5..5+k-1) -> total r=k+4=10
    # Actually let's just pick random 2-acyclic R_core (r=8), y (1), U (b=6), S_sink (a=4), x
    r, a, b = 8, 4, 7
    N = r + 1 + b + a + 1 # 21, half=10
    x = N - 1
    y = r
    U_set = set(range(r+1, r+1+b))
    S_set = set(range(r+1+b, r+1+b+a))
    adj2 = [set() for _ in range(N)]
    A1_2 = {i for i in range(N-1) if rng.random() < 0.5}
    A2_2 = set(range(N-1)) - A1_2
    def can(u, v):
        if u == v: return False
        if (u in A1_2 and v in A1_2 and u > v): return False
        if (u in A2_2 and v in A2_2 and u > v): return False
        return True
    for i in range(r):
        for j in range(r):
            if can(i, j) and rng.random() < 0.3: adj2[i].add(j)
    # make R_core sf
    for i in range(r):
        if not any(i in adj2[j] for j in range(r)):
            cands = [j for j in range(r) if can(j, i)]
            if cands: adj2[rng.choice(cands)].add(i)
    # x -> S_set, x -> y
    for s in S_set: adj2[x].add(s)
    adj2[x].add(y)
    # R_core -> y (at least one)
    for i in range(r):
        if rng.random() < 0.35: adj2[i].add(y)
    if not any(y in adj2[i] for i in range(r)): adj2[0].add(y)
    # y -> R_core (only acyclic-allowed!)
    for j in range(r):
        if can(y, j) and rng.random() < 0.35: adj2[y].add(j)
    # y -> U
    for u in U_set: adj2[y].add(u)
    # Check if Q1,Q2 on R_core differs from Q1,Q2 on R_core u {y} u U
    Rx_2 = set(range(r)) | U_set
    I_x2, S_x2, R_x2 = peel_sf(N, adj2, Rx_2)
    if len(R_x2) < 4: continue
    Qx1, Qx2 = two_set_2okp(N, adj2, R_x2, A1_2, A2_2)
    Rsf_H = set(range(r)) | {y} | U_set
    I_h2, S_h2, R_h2 = peel_sf(N, adj2, Rsf_H)
    if R_h2 != Rsf_H: continue
    Qh1, Qh2 = two_set_2okp(N, adj2, R_h2, A1_2, A2_2)
    # Check if there exists N-(x) <= R_x2 such that BOTH Qx1, Qx2 hit N-(x), while NEITHER Qh1 nor Qh2 hits N-(x)!
    # AND BOTH Qh1, Qh2 1-reach N-(x)!
    r1_h1 = Qh1 | {v for u in Qh1 for v in adj2[u] if v in R_h2}
    r1_h2 = Qh2 | {v for u in Qh2 for v in adj2[u] if v in R_h2}
    cands_1 = (Qx1 & r1_h1 & r1_h2) - (Qh1 | Qh2)
    cands_2 = (Qx2 & r1_h1 & r1_h2) - (Qh1 | Qh2)
    if cands_1 and cands_2:
        hits += 1
        if hits <= 2:
            print(f"FOUND FLIP! trial={trial} |Qh1|={len(Qh1)} |Qh2|={len(Qh2)} cands_1={cands_1} cands_2={cands_2}")
print("Total flips found:", hits)
