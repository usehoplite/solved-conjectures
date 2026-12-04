#!/usr/bin/env python3
"""
Systematically test 1-vertex and 2-vertex gadgets on all_dist2 digraphs D2 (and D2_gap).
For a gadget G(D2, c) of order n2 + k:
Every QK Q* of G(D2, c) of size <= (n2 + k)//2 must yield a valid lift to D = D1 U_c D2
(for worst-case D1 where c in Q1, |Q1| = n1//2, and Q1 may have arbitrary arcs in D1).
"""
import random
from probe_t1_cutvertex import all_small_qks, dist_to_c, random_sf_oriented, random_sf_oriented_general

def collect_hard_D2(num_each=30):
    rng = random.Random(123)
    hard = []
    # Include the 7-vertex example we found:
    adj7 = [0b10010, 0b100, 0b1101001, 0, 0b10, 0, 0]
    hard.append((7, adj7, 1, "ex7_hit"))
    for n in [5, 6, 7, 8]:
        found = 0
        for t in range(4000):
            p = rng.uniform(0.05, 0.45)
            adj = random_sf_oriented_general(n, p, rng) if t % 2 == 0 else random_sf_oriented(n, p, rng)
            qks = all_small_qks(n, adj)
            if not qks:
                continue
            for c in range(n):
                dists = {dist_to_c(adj, q, c) for q in qks}
                if dists == {2}:
                    hit = all((q & adj[c]) != 0 for q in qks)
                    if hit or (found < 5):
                        hard.append((n, adj[:], c, f"n{n}_hit{int(hit)}_{found}"))
                        found += 1
                        break
            if found >= num_each:
                break
    return hard

def can_lift_from_D2_subset(n2, adj2, c, Q2_mask, n1_parity):
    """
    Check if a subset Q2_mask of V(D2) (already independent in D2) can ALWAYS be lifted
    to a valid QK of D = D1 U_c D2 of size <= (n1 + n2 - 1)//2,
    assuming D1 is an arbitrary source-free digraph of order n1 (with parity n1_parity)
    that has a QK Q1 of size n1//2 with c in Q1.
    Returns (ok, reason).
    """
    # Budget: |Q| <= (n1 + n2 - 1)//2.
    # Let q2 = |Q2_mask|.
    # Note: n1//2 + k <= (n1 + n2 - 1)//2  <=>  k <= (n1 + n2 - 1)//2 - n1//2.
    # For n1_parity == 0 (n1 even): (n1 + n2 - 1)//2 - n1//2 = (n2 - 1)//2.
    # For n1_parity == 1 (n1 odd):  (n1 + n2 - 1)//2 - n1//2 = n2//2.
    # And if we use Lemma 2.0 on D1 - {c} (size <= (n1 - 1)//2):
    # For n1_parity == 0: (n1 - 1)//2 = n1//2 - 1, so q2 budget is n2//2!
    # For n1_parity == 1: (n1 - 1)//2 = n1//2,     so q2 budget is n2//2!
    # Wait: (n1-1)//2 + q2 <= (n1 + n2 - 1)//2:
    #   n1 even: (n1/2 - 1) + q2 <= n1/2 + (n2-1)//2  <=>  q2 <= (n2-1)//2 + 1 = (n2+1)//2!!
    #   n1 odd:  (n1-1)/2 + q2 <= (n1-1)/2 + n2//2    <=>  q2 <= n2//2!!
    q2 = bin(Q2_mask).count('1')
    all2 = (1 << n2) - 1
    # Compute 2-reach of Q2_mask in D2
    reach2 = Q2_mask
    m = Q2_mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        reach2 |= adj2[u]
        o = adj2[u]
        while o:
            lb2 = o & -o
            v = lb2.bit_length() - 1
            reach2 |= adj2[v]
            o ^= lb2
        m ^= lb

    # Also compute 2-reach of c in D2
    reach2_c = (1 << c) | adj2[c]
    o = adj2[c]
    while o:
        lb = o & -o
        v = lb.bit_length() - 1
        reach2_c |= adj2[v]
        o ^= lb

    # In-neighbors of c in D2
    in_c = 0
    for u in range(n2):
        if (adj2[u] >> c) & 1:
            in_c |= (1 << u)

    # Lift L0: c in Q2_mask, Q2_mask 2-reaches all of D2.
    # Combined Q = Q1 U Q2_mask has size n1//2 + q2 - 1.
    # Need q2 - 1 <= (n2 - 1)//2 (n1 even) or n2//2 (n1 odd), i.e., q2 <= (n2+1)//2 (n1 even) or n2//2 + 1 (n1 odd).
    if ((Q2_mask >> c) & 1) and reach2 == all2:
        lim = (n2 + 1) // 2 if n1_parity == 0 else n2 // 2 + 1
        if q2 <= lim:
            return True, "L0"

    # Lift L1: c not in Q2_mask, dist(Q2_mask, c) == 1 (i.e. Q2_mask & in_c != 0), Q2_mask 2-reaches all of D2.
    # Use Lemma 2.0 on D1 - {c} (size <= (n1-1)//2), combined size <= (n1-1)//2 + q2.
    if not ((Q2_mask >> c) & 1) and (Q2_mask & in_c) != 0 and reach2 == all2:
        lim = (n2 + 1) // 2 if n1_parity == 0 else n2 // 2
        if q2 <= lim:
            return True, "L1"

    # Lift L2: c not in Q2_mask, Q2_mask & (in_c | adj2[c]) == 0 (independent of c!),
    # AND Q2_mask U {c} 2-reaches all of D2 (i.e. (reach2 | reach2_c) == all2).
    # Combined Q = Q1 U Q2_mask has size n1//2 + q2.
    if not ((Q2_mask >> c) & 1) and (Q2_mask & (in_c | adj2[c])) == 0 and ((reach2 | reach2_c) == all2):
        lim = (n2 - 1) // 2 if n1_parity == 0 else n2 // 2
        if q2 <= lim:
            return True, "L2"

    return False, "FAIL"

def test_1v_gadgets(hard_list):
    # A 1-vertex gadget adds vertex x = n2.
    # Relations with 4 groups: {c}, N^+(c), N^-(c), R = rest.
    # Each group g has rel in {0: none, 1: g->x, 2: x->g, 3: g<->x}.
    # Total 4^4 = 256 gadgets!
    print(f"Testing all 256 1-vertex gadgets on {len(hard_list)} hard D2 instances...")
    for code in range(256):
        rels = [(code >> (2*i)) & 3 for i in range(4)]
        # Must be source-free: x must have at least one in-neighbor in every D2.
        # Since d^-(c) >= 1 and {c} non-empty, if rels[0] in {1,3} or rels[2] in {1,3} it's always sf!
        if not (rels[0] in (1, 3) or rels[2] in (1, 3)):
            continue
        ok_even_n1 = True
        ok_odd_n1 = True
        for n2, adj2, c, name in hard_list:
            in_c = sum((1 << u) for u in range(n2) if (adj2[u] >> c) & 1)
            out_c = adj2[c]
            groups = [1 << c, out_c, in_c, ((1 << n2) - 1) & ~((1 << c) | out_c | in_c)]
            adj_g = adj2[:] + [0]
            x = n2
            for gi, r in enumerate(rels):
                g = groups[gi]
                if r in (1, 3): # g -> x
                    m = g
                    while m:
                        lb = m & -m
                        u = lb.bit_length() - 1
                        adj_g[u] |= (1 << x)
                        m ^= lb
                if r in (2, 3): # x -> g
                    adj_g[x] |= g
            # Check source-free
            has_in_x = any((adj_g[u] >> x) & 1 for u in range(n2))
            if not has_in_x:
                ok_even_n1 = ok_odd_n1 = False
                break
            qks = all_small_qks(n2 + 1, adj_g, (n2 + 1) // 2)
            mask2 = (1 << n2) - 1
            for q in qks:
                q2 = q & mask2
                if ok_even_n1:
                    ok, _ = can_lift_from_D2_subset(n2, adj2, c, q2, 0)
                    if not ok:
                        ok_even_n1 = False
                if ok_odd_n1:
                    ok, _ = can_lift_from_D2_subset(n2, adj2, c, q2, 1)
                    if not ok:
                        ok_odd_n1 = False
            if not ok_even_n1 and not ok_odd_n1:
                break
        if ok_even_n1 or ok_odd_n1:
            names = ['none', '->x', 'x->', '<->']
            desc = f"c:{names[rels[0]]}, N+:{names[rels[1]]}, N-:{names[rels[2]]}, R:{names[rels[3]]}"
            print(f"  1v SURVIVOR: [{desc}]  n1_even={ok_even_n1}, n1_odd={ok_odd_n1}")

hard_list = collect_hard_D2(20)
print(f"Collected {len(hard_list)} hard D2 instances.")
test_1v_gadgets(hard_list)
