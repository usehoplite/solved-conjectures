#!/usr/bin/env python3
"""
Test whether we can kill all Banks winners inside Paley_7 (or Central_9 = C3[C3])
while keeping chi_vec(T) = 3 and every outer vertex beating <= 3 of Paley_7 (or <= 4 of Central_9).
"""

def paley7():
    n = 7
    qr = {1, 2, 4}
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and ((v - u) % n) in qr:
                adj[u] |= (1 << v)
    return n, adj

def all_max_transitive_subsets(n, adj):
    res = []
    def dfs(cand, cur):
        if cand == 0:
            # check maximality
            for v in range(n):
                if not ((cur >> v) & 1):
                    # can v be inserted into transitive cur?
                    # in a tournament, cur U {v} is transitive iff no cycle with cur,
                    # i.e. no a -> b in cur with b -> v -> a.
                    # Equivalently, out[v] & cur is a suffix of cur's topological order.
                    # Simpler: check if cur | (1<<v) is acyclic.
                    S = cur | (1 << v)
                    rem = S
                    ok = True
                    while rem:
                        # find source in rem
                        src = 0
                        m = rem
                        while m:
                            lsb = m & -m
                            u = lsb.bit_length() - 1
                            m ^= lsb
                            # u is source in rem if all other vertices in rem are in adj[u]
                            if (adj[u] & rem) == (rem ^ (1 << u)):
                                src = 1 << u
                                break
                        if not src:
                            ok = False
                            break
                        rem ^= src
                    if ok:
                        return
            res.append(cur)
            return
        m = cand
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            dfs(cand & adj[u], cur | (1 << u))
    dfs((1 << n) - 1, 0)
    return sorted(set(res))

def is_acyclic(mask, adj):
    rem = mask
    while rem:
        src = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if (adj[u] & rem) == (rem ^ (1 << u)):
                src = 1 << u
                break
        if not src:
            return False
        rem ^= src
    return True

def check_paley7_cuts():
    n, adj = paley7()
    mts = all_max_transitive_subsets(n, adj)
    print(f"Paley_7 has {len(mts)} maximal transitive subsets (all size 3).")
    # Fix a 3-acyclic partition of Paley_7: A0={0,1,2}, A1={3,4,5}, A2={6}
    A = [[0, 1, 2], [3, 4, 5], [6]]
    # For a vertex u to be added to A[c] while keeping A[c] U {u} acyclic,
    # u's out-neighborhood in A[c] must be a SUFFIX of A[c] (in topological order)!
    # For A0=[0,1,2], suffixes are: {}, {2}, {1,2}, {0,1,2}.
    # What masks M of size <= 3 (out-neighborhood of u in Paley_7) are compatible with SOME A[c]?
    compat = []
    for mask in range(1 << n):
        if bin(mask).count("1") > 3:
            continue
        # Check which A[c] can accept a vertex u with N^+(u) cap Paley_7 = mask
        ok_parts = []
        for c, part in enumerate(A):
            # mask cap part must be a suffix of part
            suffixes = [0]
            cur = 0
            for x in reversed(part):
                cur |= (1 << x)
                suffixes.append(cur)
            part_mask = sum(1 << x for x in part)
            if (mask & part_mask) in suffixes:
                ok_parts.append(c)
        if ok_parts:
            compat.append((mask, ok_parts))
    # Check if every maximal transitive subset S in mts is contained in some compatible mask of size <= 3!
    # Wait: every S in mts has size 3, so mask MUST equal S!
    covered = 0
    uncovered = []
    for S in mts:
        ok_parts = []
        for c, part in enumerate(A):
            suffixes = [0]
            cur = 0
            for x in reversed(part):
                cur |= (1 << x)
                suffixes.append(cur)
            part_mask = sum(1 << x for x in part)
            if (S & part_mask) in suffixes:
                ok_parts.append(c)
        if ok_parts:
            covered += 1
        else:
            uncovered.append([v for v in range(n) if (S >> v) & 1])
    print(f"Maximal transitive triples of Paley_7 compatible with A0={{0,1,2}}, A1={{3,4,5}}, A2={{6}}:")
    print(f"  Covered: {covered}/{len(mts)}, Uncovered: {uncovered}")

    # Wait: ANY triple S has size 3, and A2={6} has size 1, so EVERY S is compatible with A2={6}!!
    # WAIT A SECOND! If we put ALL 21 outer vertices into A2={6}, they just need to form a transitive tournament
    # with {6}, i.e., vertices beating 6 go BEFORE 6, vertices losing to 6 go AFTER 6!
    print("WAIT: Every triple S is compatible with A2={6}!")
    # Check if we can orient the 21 outer vertices u_S (with N^+(u_S) cap Paley_7 = S)
    # so that:
    #   (a) O U {6} is TRANSITIVE (i.e., O_before -> 6 -> O_after, and O_before, O_after are transitive!)
    #   (b) NO vertex of Paley_7 is in Banks(T)!
    # Wait: if O U {6} is transitive with order o_1 -> o_2 -> ... -> o_k -> 6 -> o_{k+1} -> ... -> o_21,
    # then for v in Paley_7 to NOT be in Banks(T), consider the LAST vertex of O_before... wait:
    # if v beats o_1 (the source of O!), then v -> o_1 -> o_2 -> ... -> o_k -> 6 is a transitive chain?
    # No, let's check directly for a random or structured transitive order of O_before and O_after!
    # Actually, let's just check if ANY vertex of Paley_7 is in Banks(T) when O is put in A2!
    # In fact, if u_S beats S and loses to V\S, then:
    #   - If 6 in S: u_S -> 6, so u_S in O_before.
    #   - If 6 not in S: 6 -> u_S, so u_S in O_after.
    # Look at any v != 6 in Paley_7: v beats all u_S with v not in S.
    # If u_S in O_before has v not in S, then v -> u_S -> 6.
    # Let's test if ALL of Paley_7 is non-Banks when O_before and O_after are ordered!
    # Wait: there are 9 triples containing 6 (O_before) and 12 triples not containing 6 (O_after).
    # Let's test!
    O_before = [S for S in mts if (S >> 6) & 1]
    O_after = [S for S in mts if not ((S >> 6) & 1)]
    print(f"  |O_before| = {len(O_before)}, |O_after| = {len(O_after)}")

    # Build the 28-vertex tournament with O_before -> 6 -> O_after (transitive order on O)
    # Wait: if O_before is transitive, its source u_0 beats ALL of O_before U {6} U O_after!
    # So for ANY v not in S(u_0), v -> u_0, and u_0 beats ALL of O!
    # Then {v, u_0} is only dominated by vertices in N^-(v) that beat u_0, which can ONLY be vertices in Paley_7 \ S(u_0)!
    # Let's check exact Banks(T) on this 28-vertex tournament!
    N = 7 + len(mts)
    order_O = O_before + O_after # 0..8 are before 6, 9..20 are after 6
    T_adj = [0] * N
    # Paley_7 arcs
    for u in range(7):
        T_adj[u] = adj[u]
    # Cross arcs between Paley_7 (0..6) and O (7..27)
    for i, S in enumerate(order_O):
        u = 7 + i
        for v in range(7):
            if (S >> v) & 1:
                T_adj[u] |= (1 << v)
            else:
                T_adj[v] |= (1 << u)
    # Transitive arcs inside O: 7+i -> 7+j for i < j
    for i in range(len(order_O)):
        for j in range(i + 1, len(order_O)):
            T_adj[7 + i] |= (1 << (7 + j))

    # Verify tournament and chi_vec <= 3!
    for u in range(N):
        for v in range(u + 1, N):
            assert ((T_adj[u] >> v) & 1) + ((T_adj[v] >> u) & 1) == 1
    A2_full = (1 << 6) | sum(1 << (7 + i) for i in range(len(order_O)))
    assert is_acyclic(0b0000111, T_adj)
    assert is_acyclic(0b0111000, T_adj)
    assert is_acyclic(A2_full, T_adj)
    print("  Verified 28-vertex tournament has chi_vec(T) = 3!")

    # Check which vertices of Paley_7 are in Banks(T)!
    full = (1 << N) - 1
    def is_banks(v):
        out_v = T_adj[v]
        in_v = full ^ out_v ^ (1 << v)
        def dfs(cand, uncov):
            if uncov == 0: return True
            if cand == 0: return False
            reach = 0
            m = cand
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                reach |= T_adj[u]
                m ^= lsb
            if (uncov & ~reach) != 0: return False
            m = cand
            while m:
                lsb = m & -m
                c = lsb.bit_length() - 1
                m ^= lsb
                if dfs(cand & T_adj[c], uncov & ~T_adj[c]):
                    return True
            return False
        return dfs(out_v, in_v)

    p7_banks = [v for v in range(7) if is_banks(v)]
    print(f"  Paley_7 vertices in Banks(T_28): {p7_banks}")

if __name__ == "__main__":
    check_paley7_cuts()
