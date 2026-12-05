from collections import deque
from fractions import Fraction
import random

def make_D_6_plus_k(k):
    n = 6 + k
    adj = [set() for _ in range(n)]
    for i in range(6):
        adj[i].add((i + 1) % 6)
    for w in range(6, 6 + k):
        adj[1].add(w)
        adj[4].add(w)
        adj[w].add(0)
    return n, adj

def in_adj(n, adj):
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    return radj

def is_sf(n, adj):
    radj = in_adj(n, adj)
    return all(len(radj[u]) > 0 for u in range(n))

def is_sink_free(n, adj):
    return all(len(adj[u]) > 0 for u in range(n))

def is_oriented(n, adj):
    for u in range(n):
        for v in adj[u]:
            if u in adj[v]:
                return False
    return True

def is_sc(n, adj):
    for start in range(n):
        vis = {start}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != n:
            return False
    return True

def compute_ASU(n, adj, u):
    radj = in_adj(n, adj)
    A = {u} | adj[u]
    S = {x for x in range(n) if x not in A and radj[x].issubset(A)}
    U = {x for x in range(n) if x not in (A | S) and radj[x].issubset(A | S)}
    return A, S, U, len(S) - len(U)

def is_indep_qk(n, adj, Q):
    Q = set(Q)
    for u in Q:
        if adj[u] & Q:
            return False
    cov1 = set(Q)
    for u in Q:
        cov1 |= adj[u]
    cov2 = set(cov1)
    for u in cov1:
        cov2 |= adj[u]
    return len(cov2) == n

def nif_peel(n, adj, B):
    rem = set(range(n)) - set(B)
    I, J, W = set(), set(), set()
    while True:
        in_deg = {u: 0 for u in rem}
        for u in rem:
            for v in adj[u]:
                if v in rem:
                    in_deg[v] += 1
        srcs = [u for u in rem if in_deg[u] == 0]
        if not srcs:
            break
        non_iso = [u for u in srcs if any(v in rem for v in adj[u])]
        if non_iso:
            w = min(non_iso)
            I.add(w)
            out_w = {v for v in adj[w] if v in rem}
            J |= out_w
            rem -= ({w} | out_w)
        else:
            for w in srcs:
                W.add(w)
                rem.remove(w)
            break
    return I, J, W, rem

n, adj = make_D_6_plus_k(3)
print("=== D_9 Verification ===")
print(f"n={n}, SF={is_sf(n,adj)}, sink_free={is_sink_free(n,adj)}, oriented={is_oriented(n,adj)}, SC={is_sc(n,adj)}")
for u in range(n):
    A, S, U, f = compute_ASU(n, adj, u)
    print(f"  u={u}: A={sorted(A)}, S={sorted(S)}, U={sorted(U)}, f={f}")

all_qks = []
qks_with_2_no_4 = []
for mask in range(1 << n):
    Q = [i for i in range(n) if (mask >> i) & 1]
    if is_indep_qk(n, adj, Q):
        all_qks.append(Q)
        if 2 in Q and 4 not in Q:
            qks_with_2_no_4.append(Q)

print(f"Total independent QKs of D_9: {len(all_qks)}, min size: {min(len(q) for q in all_qks)}")
print(f"QKs with 2 in Q and 4 not in Q: {qks_with_2_no_4}")
print(f"Small QKs (|Q|<=4) of D_9: {[q for q in all_qks if len(q) <= 4]}")

v, s1 = 0, 2
Av, Sv, Uv, fv = compute_ASU(n, adj, v)
As1, Ss1, Us1, fs1 = compute_ASU(n, adj, s1)
S_both = Sv & Ss1
S_new = Ss1 - (Av | Sv)
print(f"\nFor v={v}, s1={s1}: S_both={sorted(S_both)}, S_new={sorted(S_new)}")
for name, B in [("delete_Snew", Av | As1 | S_both | S_new), ("keep_Snew", Av | As1 | S_both)]:
    I, J, W, R = nif_peel(n, adj, B)
    print(f"  {name}: B={sorted(B)} -> I={sorted(I)}, J={sorted(J)}, W={sorted(W)}, R={sorted(R)}")
