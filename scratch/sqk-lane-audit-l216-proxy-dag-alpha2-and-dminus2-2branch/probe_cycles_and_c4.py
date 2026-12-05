import itertools

def check_proxy_cycle(n, adj):
    for i in range(n):
        j = (i + 1) % n
        if not ((adj[j] >> i) & 1):
            return False, f"missing {j}->{i}"
        if (adj[i] >> j) & 1:
            return False, f"forbidden {i}->{j}"
        for w in range(n):
            if ((adj[i] >> w) & 1) and ((adj[w] >> j) & 1):
                return False, f"2-path {i}->{w}->{j}"
    return True, "ok"

def alpha_le_2(n, adj):
    for a, b, c in itertools.combinations(range(n), 3):
        ab = ((adj[a] >> b) & 1) or ((adj[b] >> a) & 1)
        ac = ((adj[a] >> c) & 1) or ((adj[c] >> a) & 1)
        bc = ((adj[b] >> c) & 1) or ((adj[c] >> b) & 1)
        if not (ab or ac or bc):
            return False, (a, b, c)
    return True, None

print("=== 1. Proxy Cycles of Length L = 4..12 under alpha(D) <= 2 ===")
for L in range(4, 13):
    if L % 2 == 0 and L >= 6:
        S = {L - 1} | set(range(4, L, 2))
        adj = [0] * L
        for i in range(L):
            for s in S:
                adj[i] |= (1 << ((i + s) % L))
        ok_p, msg_p = check_proxy_cycle(L, adj)
        ok_a, _ = alpha_le_2(L, adj)
        print(f"Even L={L}: S={sorted(S)} -> proxy_cycle={ok_p} ({msg_p}), alpha<=2={ok_a}")

for L in [5, 7, 9, 11]:
    adj = [0] * L
    for i in range(L):
        adj[(i + 1) % L] |= (1 << i)
    for rule_name, rule in [
        ("desc_same_parity", lambda u, v: (u % 2 == v % 2) and u > v and not (u == L-1 and v == 0)),
        ("asc_same_parity", lambda u, v: (u % 2 == v % 2) and u < v and not (v == L-1 and u == 0)),
    ]:
        adj2 = list(adj)
        for u in range(L):
            for v in range(L):
                if u != v and rule(u, v):
                    adj2[u] |= (1 << v)
        ok_p, msg_p = check_proxy_cycle(L, adj2)
        ok_a, _ = alpha_le_2(L, adj2)
        print(f"Odd L={L} ({rule_name}): proxy_cycle={ok_p} ({msg_p}), alpha<=2={ok_a}")

print("\n=== 2. Testing C4 + u in B (|B|=5, n=6) ===")
def find_c4_plus_u():
    found = 0
    for e4 in itertools.product([0, 1], repeat=4):
        if not (e4[0] or e4[2]):
            continue
        if not (e4[1] or e4[3]):
            continue
        for to5 in itertools.product([0, 1], repeat=5):
            if to5[0] or to5[2]:
                continue
            if sum(to5) == 0:
                continue
            for fr5 in itertools.product([0, 1], repeat=5):
                if not fr5[4]:
                    continue
                adj = [0] * 6
                adj[1] |= 1 << 0
                adj[2] |= 1 << 1
                adj[3] |= 1 << 2
                adj[0] |= 1 << 3
                for i in range(4):
                    if e4[i]:
                        adj[4] |= 1 << i
                for i in range(5):
                    if to5[i]:
                        adj[i] |= 1 << 5
                    if fr5[i]:
                        adj[5] |= 1 << i
                ok = True
                for i in range(4):
                    j = (i + 1) % 4
                    if any(((adj[i] >> w) & 1) and ((adj[w] >> j) & 1) for w in range(6)):
                        ok = False
                        break
                if not ok:
                    continue
                ok_a, _ = alpha_le_2(6, adj)
                if not ok_a:
                    continue
                U = []
                for v in range(6):
                    r = (1 << v) | adj[v]
                    for w in range(6):
                        if (adj[v] >> w) & 1:
                            r |= adj[w]
                    U.append([u for u in range(6) if not ((r >> u) & 1)])
                if U[5] != []:
                    continue
                if any(U[i] == [] for i in range(5)):
                    continue
                if any((5 in U[i]) and ((adj[5] >> i) & 1) for i in range(4)):
                    continue
                if (5 in U[4]) and ((adj[5] >> 4) & 1):
                    continue
                found += 1
                if found <= 3:
                    print(f"FOUND n=6 C4+u example #{found}!")
                    print("  adj:", {v: [w for w in range(6) if (adj[v] >> w) & 1] for v in range(6)})
                    print("  U:", {v: U[v] for v in range(6)})
                    gp = {v: [z for z in U[v] if (adj[z] >> v) & 1] for v in range(5)}
                    print("  G_proxy:", gp)
    print(f"Total n=6 C4+u examples: {found}")

find_c4_plus_u()

print("\n=== 3. Exact search for L=5, 7 proxy cycles under alpha(D) <= 2 ===")
def search_odd_cycle(L):
    adj = [0] * L
    for i in range(L):
        adj[(i + 1) % L] |= 1 << i
    pairs = []
    pair_idx = {}
    for u in range(L):
        for v in range(u + 1, L):
            d = min((v - u) % L, (u - v) % L)
            if d >= 2:
                opts = [()]
                if v != (u + 2) % L:
                    opts.append(((u, v),))
                if u != (v + 2) % L:
                    opts.append(((v, u),))
                if v != (u + 2) % L and u != (v + 2) % L:
                    opts.append(((u, v), (v, u)))
                pair_idx[(u, v)] = len(pairs)
                pairs.append((u, v, opts))

    triples_by_last = [[] for _ in range(len(pairs))]
    for a, b, c in itertools.combinations(range(L), 3):
        if min((b-a)%L, (a-b)%L) >= 2 and min((c-a)%L, (a-c)%L) >= 2 and min((c-b)%L, (b-c)%L) >= 2:
            last = max(pair_idx[(a, b)], pair_idx[(a, c)], pair_idx[(b, c)])
            triples_by_last[last].append((a, b, c))

    solutions = []
    def bt(idx, adj):
        if len(solutions) >= 5:
            return
        if idx == len(pairs):
            solutions.append(list(adj))
            return
        u, v, opts = pairs[idx]
        for opt in opts:
            new_adj = list(adj)
            for a, b in opt:
                new_adj[a] |= 1 << b
            ok = True
            for a, b in opt:
                if (new_adj[b] >> ((a + 1) % L)) & 1:
                    ok = False; break
                if (new_adj[(b - 1) % L] >> a) & 1:
                    ok = False; break
            if not ok:
                continue
            # Check triples finalized at idx
            for a, b, c in triples_by_last[idx]:
                ab = ((new_adj[a] >> b) & 1) or ((new_adj[b] >> a) & 1)
                ac = ((new_adj[a] >> c) & 1) or ((new_adj[c] >> a) & 1)
                bc = ((new_adj[b] >> c) & 1) or ((new_adj[c] >> b) & 1)
                if not (ab or ac or bc):
                    ok = False; break
            if not ok:
                continue
            bt(idx + 1, new_adj)

    bt(0, adj)
    print(f"L={L}: found {len(solutions)} solutions (capped at 5)")
    if solutions:
        sol = solutions[0]
        print("  Example adj:", {v: [w for w in range(L) if (sol[v] >> w) & 1] for v in range(L)})
        ok_p, msg_p = check_proxy_cycle(L, sol)
        ok_a, _ = alpha_le_2(L, sol)
        print(f"  Verify: proxy_cycle={ok_p} ({msg_p}), alpha<=2={ok_a}")

search_odd_cycle(5)
search_odd_cycle(7)
