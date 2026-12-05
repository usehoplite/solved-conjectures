from itertools import combinations, product

def all_qks(n, adj):
    qks = []
    for r in range(1, n+1):
        for S in combinations(range(n), r):
            Sset = set(S)
            if any(v in adj[u] for u in Sset for v in Sset):
                continue
            n1 = set(Sset)
            for u in Sset:
                n1 |= adj[u]
            n2 = set(n1)
            for u in n1:
                n2 |= adj[u]
            if len(n2) == n:
                qks.append((frozenset(Sset), frozenset(n1)))
    return qks

def all_sp_pairs(n, adj):
    qks = all_qks(n, adj)
    pairs = []
    for i in range(len(qks)):
        for j in range(i+1, len(qks)):
            q1, n1 = qks[i]
            q2, n2 = qks[j]
            if not (q1 & q2) and len(n1 | n2) == n:
                pairs.append((q1, q2))
    return pairs

def is_acyclic(verts, adj):
    verts = set(verts)
    indeg = {v: sum(1 for u in verts if v in adj[u]) for v in verts}
    q = [v for v in verts if indeg[v] == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        for v in adj[u]:
            if v in verts:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(verts)

def is_2dicol(n, adj):
    for r in range(1, n):
        for U in combinations(range(n), r):
            T = set(range(n)) - set(U)
            if is_acyclic(U, adj) and is_acyclic(T, adj):
                return (set(U), T)
    return None

def search_case(Q1, Q2, d1, d2, forbid_q_cross=True):
    # Q1, Q2 disjoint sets, d1 in N+(Q1)\N+[Q2], d2 in N+(Q2)\N+[Q1]
    pairs_allowed = []
    for u in range(6):
        for v in range(u+1, 6):
            can_uv = True
            can_vu = True
            if u in Q1 and v in Q1: can_uv = can_vu = False
            if u in Q2 and v in Q2: can_uv = can_vu = False
            forb1 = ({d2} | Q2) if forbid_q_cross else {d2}
            forb2 = ({d1} | Q1) if forbid_q_cross else {d1}
            if u in Q1 and v in forb1: can_uv = False
            if v in Q1 and u in forb1: can_vu = False
            if u in Q2 and v in forb2: can_uv = False
            if v in Q2 and u in forb2: can_vu = False
            opts = [0]
            if can_uv: opts.append(1)
            if can_vu: opts.append(2)
            if len(opts) > 1:
                pairs_allowed.append((u, v, opts))
    tot = 1
    for _,_,o in pairs_allowed: tot *= len(o)
    print(f"Case Q1={Q1} Q2={Q2} forbid_q={forbid_q_cross}: {len(pairs_allowed)} pairs, {tot} configs")
    if tot > 300000:
        print("  (skipping large)")
        return
    found = 0
    for choice in product(*(o for _,_,o in pairs_allowed)):
        adj = {i: set() for i in range(6)}
        for (u, v, _), c in zip(pairs_allowed, choice):
            if c == 1: adj[u].add(v)
            elif c == 2: adj[v].add(u)
        n1 = set(Q1)
        for u in Q1: n1 |= adj[u]
        n2 = set(Q2)
        for u in Q2: n2 |= adj[u]
        if d1 not in n1 or d2 not in n2 or len(n1 | n2) < 6:
            continue
        if any(not any(v in adj[u] for u in range(6)) for v in range(6)):
            continue
        sp = all_sp_pairs(6, adj)
        if len(sp) == 1 and set(sp[0]) == {frozenset(Q1), frozenset(Q2)}:
            d2c = is_2dicol(6, adj)
            if d2c is not None:
                found += 1
                if found <= 3:
                    arcs = [(u, v) for u in range(6) for v in sorted(adj[u])]
                    print(f"  FOUND #{found}: arcs({len(arcs)})={arcs}, 2-dicol={d2c}")
    print(f"  Total found: {found}")

def search_11():
    # Q1={0}, Q2={3}, d1=1, d2=4, fixed 0->1, 3->4
    # Forbidden: 0->{3,4}, 3->{0,1}
    # Also 2 and 5 must be in N+(0) U N+(3), WLOG 0->2 (or 3->2).
    # Try symmetric under (0<->3, 1<->4, 2<->5):
    # Orbits of unordered pairs:
    # 0->1, 3->4 fixed
    # {0,2} & {3,5}: 0->2 or 2->0 or none
    # {0,5} & {3,2}: 0->5 or 5->0 or none
    # {1,2} & {4,5}: 1->2 or 2->1 or none
    # {1,5} & {4,2}: 1->5 or 5->1 or none
    # {1,3} & {4,0}: 1->3 or none (3->1 forbidden!)
    # {1,4}: none (if symmetric!) -> actually can break sym!
    # Let's check symmetric first (very fast: 3^4 * 2^2 = 324 configs!)
    # Wait: also {2,5} can be none or 2->5 (breaks sym). Let's include {1,4} and {2,5} breaking sym: 324 * 9 = 2916!
    opts_sym = [
        ('02', [0, 1, 2]), # 1: 0->2 & 3->5, 2: 2->0 & 5->3
        ('05', [0, 1, 2]), # 1: 0->5 & 3->2, 2: 5->0 & 2->3
        ('12', [0, 1, 2]),
        ('15', [0, 1, 2]),
        ('13', [0, 1]),    # 1: 1->3 & 4->0
        ('14', [0, 1]),    # 1: 1->4
        ('25', [0, 1]),    # 1: 2->5
    ]
    found = 0
    for c02, c05, c12, c15, c13, c14, c25 in product(*(o for _, o in opts_sym)):
        adj = {i: set() for i in range(6)}
        adj[0].add(1); adj[3].add(4)
        if c02 == 1: adj[0].add(2); adj[3].add(5)
        elif c02 == 2: adj[2].add(0); adj[5].add(3)
        if c05 == 1: adj[0].add(5); adj[3].add(2)
        elif c05 == 2: adj[5].add(0); adj[2].add(3)
        if c12 == 1: adj[1].add(2); adj[4].add(5)
        elif c12 == 2: adj[2].add(1); adj[5].add(4)
        if c15 == 1: adj[1].add(5); adj[4].add(2)
        elif c15 == 2: adj[5].add(1); adj[2].add(4)
        if c13 == 1: adj[1].add(3); adj[4].add(0)
        if c14 == 1: adj[1].add(4)
        if c25 == 1: adj[2].add(5)
        if not ({2, 5} <= (adj[0] | adj[3])): continue
        if any(not any(v in adj[u] for u in range(6)) for v in range(6)): continue
        sp = all_sp_pairs(6, adj)
        if len(sp) == 1 and set(sp[0]) == {frozenset({0}), frozenset({3})}:
            d2c = is_2dicol(6, adj)
            if d2c is not None:
                found += 1
                if found <= 5:
                    arcs = [(u, v) for u in range(6) for v in sorted(adj[u])]
                    print(f"FOUND (1,1) #{found}: arcs({len(arcs)})={arcs}, 2-dicol={d2c}")
    print("Total (1,1) found:", found)

search_11()
