import random

def N1_closed(adj, S):
    res = S
    m = S
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def N2_closed(adj, S):
    return N1_closed(adj, N1_closed(adj, S))

def is_sc(adj, n):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lsb = m & -m
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                m ^= lsb
        if vis != full:
            return False
    return True

def test_adversarial_zi1_c3():
    """
    Try to build an oriented SC alpha<=2 digraph with Delta(D_bar)<=3,
    non-QK IS-maximizer S={4}, U={0}, B={1,2,3} (1->2->3->1),
    Z_1 = {5} (for {0, 1}), where N_{D_bar}(5) = {6, 7, 8} is a C3 (6->7->8->6),
    and {5, 6}, {5, 7}, {5, 8} ALL fail to be QKs!
    For {5, 6} to miss w1, {5, 7} to miss w2, {5, 8} to miss w3:
    Need 3 more vertices w1=9, w2=10, w3=11 (n=12).
    """
    n = 12
    full = (1 << n) - 1
    # Non-edges:
    # (0,1), (0,2), (0,3) -> deg 0 is 3, deg 1,2,3 are 1
    # (5,6), (5,7), (5,8) -> deg 5 is 3, deg 6,7,8 are 1
    # All other pairs are ADJACENT! So Delta(D_bar) = 3 and D_bar = K_{1,3} + K_{1,3} (triangle-free, alpha<=2)!
    gbar = [0] * n
    for u, v in [(0,1),(0,2),(0,3),(5,6),(5,7),(5,8)]:
        gbar[u] |= (1 << v)
        gbar[v] |= (1 << u)

    adj = [0] * n
    def add_arc(u, v):
        assert u != v and not ((gbar[u] >> v) & 1)
        adj[u] |= (1 << v)

    # B = {1,2,3}: 1->2->3->1
    add_arc(1, 2); add_arc(2, 3); add_arc(3, 1)
    # 0 -> 4, 4 -> 1, 2, 3
    add_arc(0, 4); add_arc(4, 1); add_arc(4, 2); add_arc(4, 3)
    # Put 6, 7, 8 in N+(0) and 4 -> 6, 7, 8 (so 0 -> 6,7,8 and 4 -> 6,7,8; 0 still not in N2[4]!)
    for v in [6, 7, 8]:
        add_arc(0, v)
        add_arc(4, v)
    # 6->7->8->6 (C3 on T_5)
    add_arc(6, 7); add_arc(7, 8); add_arc(8, 6)
    # 5 in Z_1 (missed by {0, 1}):
    # 5 -> 0, 5 -> 4, 5 -> 1, 5 -> 2, 3 -> 5 (unique in-neighbor in B is b_3 = 3)
    add_arc(5, 0); add_arc(5, 4); add_arc(5, 1); add_arc(5, 2); add_arc(3, 5)
    # w1=9, w2=10, w3=11:
    # To be missed by {5, 6}, w1=9 must beat 5, 6, 7, and lose to 8 (so 8->9, making 9 in N2[0] via 0->8->9!)
    # Similarly: 6->10, 7->11, and 10 beats 5,7,8; 11 beats 5,8,6!
    # Also 9, 10, 11 must beat EVERY out-neighbor of 5 (i.e. 0, 4, 1, 2) so 5 doesn't 2-cover them!
    for w in [9, 10, 11]:
        for x in [5, 0, 4, 1, 2]:
            add_arc(w, x)
        # 3 -> w? Wait: 5 loses to 3, so 3 is NOT in N+(5); let w -> 3 or 3 -> w (make w -> 3 so 3 doesn't beat w, wait 3->5 so doesn't matter)
        add_arc(w, 3)
    add_arc(8, 9); add_arc(9, 6); add_arc(9, 7)
    add_arc(6, 10); add_arc(10, 7); add_arc(10, 8)
    add_arc(7, 11); add_arc(11, 8); add_arc(11, 6)
    # Orient 9, 10, 11 as a C3: 9->10->11->9
    add_arc(9, 10); add_arc(10, 11); add_arc(11, 9)
    # Remaining pairs: between {1,2,3} and {6,7,8}:
    # Since 5 -> 1, 2, we need 1, 2 NOT to beat 9, 10, 11 (already set w -> 1,2), and 1,2 -> 6,7,8 doesn't hurt (already 6,7,8 nonadj to 5)
    # Wait: 1 -> 6,7,8 would make 6,7,8 in N+[1] which is fine. Set 6,7,8 -> 1,2,3?
    # Wait: we need 5 NOT in N2[{0, 1}]: 5 is already non-adj to 6,7,8, so 1->6,7,8 can't reach 5!
    for b in [1, 2, 3]:
        for v in [6, 7, 8]:
            add_arc(b, v)

    # Verify all pairs oriented iff not in gbar
    for i in range(n):
        for j in range(i + 1, n):
            eij = (adj[i] >> j) & 1
            eji = (adj[j] >> i) & 1
            non = (gbar[i] >> j) & 1
            assert (eij + eji + non) == 1, f"bad pair ({i},{j})"

    print(f"Adversarial n=12: is_sc={is_sc(adj, n)}")
    print(f"  U(S={{4}}) = {[v for v in range(n) if not ((N2_closed(adj, 1<<4) >> v) & 1)]}")
    for b in [1, 2, 3]:
        Z = full & ~N2_closed(adj, (1 << 0) | (1 << b))
        print(f"  Z({{0,{b}}}) = {[v for v in range(n) if (Z >> v) & 1]}")
    for k in [6, 7, 8]:
        miss = full & ~N2_closed(adj, (1 << 5) | (1 << k))
        print(f"  N2_miss({{5,{k}}}) = {[v for v in range(n) if (miss >> v) & 1]}")
    print(f"  adj = {adj}")

if __name__ == "__main__":
    test_adversarial_zi1_c3()
