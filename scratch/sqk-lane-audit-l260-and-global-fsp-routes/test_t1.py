from collections import deque
from fractions import Fraction
import random
import sys
sys.path.insert(0, 'scratch/sqk-lane-audit-l260-and-global-fsp-routes')
import explore as E

def build_U_split(p):
    n = 10 + 3 * p
    adj = [set() for _ in range(n)]
    v0, v1a, v1b, u3, u0, vx = 0, 1, 2, 3, 4, 5
    R = [6, 7, 8, 9]
    S = [10 + j for j in range(p)]
    F = [10 + p + j for j in range(p)]
    W = [10 + 2 * p + j for j in range(p)]

    for i in range(4):
        adj[R[i]].add(R[(i + 1) % 4])
        adj[R[i]].add(v0)
    adj[v0].add(v1a)
    adj[v0].add(v1b)
    for j in range(p):
        adj[v1a].add(S[j])
        adj[v1b].add(W[j])
        adj[S[j]].add(u3)
        adj[u3].add(F[j])
        adj[F[j]].add(W[j])
        adj[W[j]].add(v0)
    adj[v1b].add(S[0])
    adj[R[0]].add(u0)
    for j in range(p):
        adj[S[j]].add(u0)
    adj[u0].add(vx)
    adj[vx].add(v0)
    return n, adj, (v0, v1a, v1b, u3, u0, vx, R, S, F, W)

print("=== Test U_p^split ===")
for p in (7, 8):
    n, adj, parts = build_U_split(p)
    v0, v1a, v1b, u3, u0, vx, R, S, F, W = parts
    radj = E.in_adj(n, adj)
    fs = [E.compute_ASU(n, adj, u, radj)[3] for u in range(n)]
    print(f"U_{p}^split: n={n}, SF={E.is_sf(n, adj)}, sink_free={E.is_sink_free(n, adj)}, ori={E.is_oriented(n, adj)}")
    print(f"  f(0)={fs[0]}, min_f={min(fs)}, argmins={[u for u in range(n) if fs[u]==min(fs)]}")
    print(f"  f(1a)={fs[v1a]}, f(1b)={fs[v1b]}, f(u3)={fs[u3]}, f(u0)={fs[u0]}, f(vx)={fs[vx]}")
    print(f"  f(R)={[fs[r] for r in R]}, f(S[:2])={[fs[s] for s in S[:2]]}, f(F[:2])={[fs[x] for x in F[:2]]}, f(W[:2])={[fs[w] for w in W[:2]]}")

print("\n=== Search C9_fd ===")
found_c9 = None
for mask in range(1, 1 << 8):
    steps = [k + 1 for k in range(8) if (mask >> k) & 1]
    n = 9
    adj = [{(u + k) % n for k in steps} for u in range(n)]
    if not (E.is_sf(n, adj) and E.is_sink_free(n, adj) and E.is_sc(n, adj)):
        continue
    radj = E.in_adj(n, adj)
    if all(E.compute_ASU(n, adj, u, radj)[3] >= len(adj[u]) for u in range(n)):
        print("Circulant C9_fd steps:", steps, "ori:", E.is_oriented(n, adj))
        found_c9 = adj
        break

if not found_c9:
    for mask in range(1, 1 << 15):
        adj = [set() for _ in range(9)]
        bit = 0
        for i in range(3):
            for j in range(3):
                for ds in (0, 1):
                    if i == j and ds == 0:
                        continue
                    if (mask >> bit) & 1:
                        for r in range(3):
                            adj[3*r + i].add(3*((r + ds) % 3) + j)
                    bit += 1
        if not (E.is_sf(9, adj) and E.is_sink_free(9, adj) and E.is_sc(9, adj)):
            continue
        radj = E.in_adj(9, adj)
        ok = True
        for i in range(3):
            if E.compute_ASU(9, adj, i, radj)[3] < len(adj[i]):
                ok = False
                break
        if ok:
            print("Found 3-symmetric C9_fd! edges:", [(u, sorted(adj[u])) for u in range(9)])
            print("  ori:", E.is_oriented(9, adj))
            for u in range(3):
                A, S, U, f = E.compute_ASU(9, adj, u, radj)
                print(f"  u={u}: d+={len(adj[u])}, |S|={len(S)}, |U|={len(U)}, f={f}")
            found_c9 = adj
            break
    if not found_c9:
        print("No 3-symmetric C9_fd in ds in {0,1}")
