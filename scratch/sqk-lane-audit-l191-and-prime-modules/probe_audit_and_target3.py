import random
from probe_d4_mod import find_qks
from probe_relaxed_hd import is_sc

def has_kernel(n, adj):
    # out-kernel: independent set K with N+[K] = V
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    undir = [adj[u] | in_adj[u] for u in range(n)]
    all_v = set(range(n))
    found = [False]
    def bt(i, cur, forb):
        if found[0]:
            return
        if i == n:
            if cur:
                cov = set(cur)
                for u in cur:
                    cov |= adj[u]
                if cov == all_v:
                    found[0] = True
            return
        bt(i + 1, cur, forb)
        if i not in forb:
            cur.append(i)
            bt(i + 1, cur, forb | undir[i])
            cur.pop()
    bt(0, [], set())
    return found[0]

def check_sp_vs_weak2is(n, adj):
    all_v = set(range(n))
    qks = find_qks(n, adj)
    sp = False
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if qks[i][0].isdisjoint(qks[j][0]) and (qks[i][1] | qks[j][1]) == all_v:
                sp = True
                break
        if sp:
            break
    if sp:
        return True, True
    # Check Weak-2-IS-Cover: two disjoint independent sets A1, A2 with N+[A1] u N+[A2] = V
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    undir = [adj[u] | in_adj[u] for u in range(n)]
    indep = []
    def bt(i, cur, forb):
        if i == n:
            if cur:
                s = frozenset(cur)
                cov = set(s)
                for u in s:
                    cov |= adj[u]
                indep.append((s, cov))
            return
        bt(i + 1, cur, forb)
        if i not in forb:
            cur.append(i)
            bt(i + 1, cur, forb | undir[i])
            cur.pop()
    bt(0, [], set())
    w2 = False
    pair = None
    for i in range(len(indep)):
        for j in range(i + 1, len(indep)):
            if indep[i][0].isdisjoint(indep[j][0]) and (indep[i][1] | indep[j][1]) == all_v:
                w2 = True
                pair = (sorted(indep[i][0]), sorted(indep[j][0]))
                break
        if w2:
            break
    return False, (w2, pair)

# Test: Take P7 (0..6) and add vertex 7 with arcs from/to P7 so H is kernel-less, NOT Strong P, yet has Weak-2-IS-Cover!
P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
found_sep = None
rng = random.Random(42)
for trial in range(2000):
    # Add 1 or 2 vertices to P7
    n = 8
    adj = [set(s) for s in P7_adj] + [set()]
    for i in range(7):
        r = rng.randrange(3)
        if r == 0:
            adj[7].add(i)
        elif r == 1:
            adj[i].add(7)
        # r == 2: non-adjacent!
    # ensure source-free
    if any(not any(v in adj[u] for u in range(n)) for v in range(n)):
        continue
    if has_kernel(n, adj):
        continue
    sp, res = check_sp_vs_weak2is(n, adj)
    if not sp and res[0]:
        found_sep = (n, adj, res[1], is_sc(n, adj))
        print(f"AUDIT CATCH CONFIRMED! trial={trial}, n={n}, SC={found_sep[3]}, Weak-2-IS-Cover={res[1]}")
        print("  adj =", [sorted(s) for s in adj])
        break

if not found_sep:
    print("No n=8 separation found in 2000 trials; trying P7 + 1 vertex with digons or n=9...")
    for trial in range(2000):
        n = 9
        adj = [set(s) for s in P7_adj] + [set(), set()]
        for u in [7, 8]:
            for i in range(7):
                r = rng.randrange(3)
                if r == 0: adj[u].add(i)
                elif r == 1: adj[i].add(u)
        r = rng.randrange(3)
        if r == 0: adj[7].add(8)
        elif r == 1: adj[8].add(7)
        if any(not any(v in adj[u] for u in range(n)) for v in range(n)):
            continue
        if has_kernel(n, adj):
            continue
        sp, res = check_sp_vs_weak2is(n, adj)
        if not sp and res[0]:
            found_sep = (n, adj, res[1], is_sc(n, adj))
            print(f"AUDIT CATCH CONFIRMED! trial={trial}, n={n}, SC={found_sep[3]}, Weak-2-IS-Cover={res[1]}")
            print("  adj =", [sorted(s) for s in adj])
            break

if found_sep:
    nH, adjH, pair, sc = found_sep
    # Verify DMK(H) actually satisfies Strong P while H fails Strong P!
    N = 2 * nH
    dmk = [set() for _ in range(N)]
    for u in range(nH):
        for v in adjH[u]:
            dmk[u].add(v)
        dmk[u].add(nH + u)
        dmk[nH + u].add(u)
    A1, A2 = set(pair[0]), set(pair[1])
    N1 = set(A1)
    for u in A1: N1 |= adjH[u]
    N2 = set(A2)
    for u in A2: N2 |= adjH[u]
    Q1 = A1 | {nH + v for v in range(nH) if v not in N1} | {nH + v for v in (N1 - A1) & (N2 - A2)}
    Q2 = A2 | {nH + v for v in range(nH) if v not in N2}
    # Verify Q1, Q2 are disjoint QKs of DMK(H) with N+[Q1] u N+[Q2] = V(DMK(H))
    all_N = set(range(N))
    def is_qk(Q):
        for u in Q:
            for v in Q:
                if v in dmk[u]: return False
        n1 = set()
        for u in Q: n1 |= dmk[u]
        n2 = set()
        for u in n1: n2 |= dmk[u]
        return (Q | n1 | n2) == all_N, Q | n1
    ok1, cov1 = is_qk(Q1)
    ok2, cov2 = is_qk(Q2)
    print(f"  DMK(H) (N={N}, SC={is_sc(N, dmk)}): Q1 valid={ok1}, Q2 valid={ok2}, disjoint={Q1.isdisjoint(Q2)}, full_cov={(cov1 | cov2) == all_N}")
