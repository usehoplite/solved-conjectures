#!/usr/bin/env python3
"""
Check which hard all_dist2 digraphs D2 ACTUALLY have a QK containing c (of ANY size),
and test 1-vertex gadgets on those!
Also check Case A2: even n1, does there exist oriented sf D1 where EVERY QK of size <= n1//2
has size == n1//2 AND dist(Q1, c) == 2?
"""
import random
from probe_t1_cutvertex import all_small_qks, dist_to_c, random_sf_oriented, random_sf_oriented_general
from search_t1_gadgets import can_lift_from_D2_subset

def has_any_qk_with_c(n, adj, c):
    # Does D have ANY QK (of any size) containing c?
    qks = all_small_qks(n, adj, n)
    return any((q >> c) & 1 for q in qks)

rng = random.Random(777)
hard_with_c = []
hard_no_c = 0
for n in [5, 6, 7, 8]:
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
                if not hit:
                    continue
                if has_any_qk_with_c(n, adj, c):
                    hard_with_c.append((n, adj[:], c))
                else:
                    hard_no_c += 1
                break
print(f"Found {len(hard_with_c)} all_dist2_hit_N+ WITH a QK containing c, and {hard_no_c} WITHOUT any QK containing c.")
for i, (n, adj, c) in enumerate(hard_with_c[:5]):
    qks_all = all_small_qks(n, adj, n)
    qks_c = [q for q in qks_all if (q >> c) & 1]
    min_c = min(bin(q).count('1') for q in qks_c)
    qks_sm = all_small_qks(n, adj)
    print(f"  ex {i}: n={n}, c={c}, #small_qks={len(qks_sm)}, min_qk_with_c={min_c}, adj={[bin(x) for x in adj]}")

# Now test all 256 1-vertex gadgets on hard_with_c!
if hard_with_c:
    print("Testing 256 1-vertex gadgets on hard_with_c...")
    for code in range(256):
        rels = [(code >> (2*i)) & 3 for i in range(4)]
        if not (rels[0] in (1, 3) or rels[2] in (1, 3)):
            continue
        ok0 = ok1 = True
        for n2, adj2, c in hard_with_c:
            in_c = sum((1 << u) for u in range(n2) if (adj2[u] >> c) & 1)
            out_c = adj2[c]
            groups = [1 << c, out_c, in_c, ((1 << n2) - 1) & ~((1 << c) | out_c | in_c)]
            adj_g = adj2[:] + [0]
            x = n2
            for gi, r in enumerate(rels):
                g = groups[gi]
                if r in (1, 3):
                    m = g
                    while m:
                        lb = m & -m
                        u = lb.bit_length() - 1
                        adj_g[u] |= (1 << x)
                        m ^= lb
                if r in (2, 3):
                    adj_g[x] |= g
            qks = all_small_qks(n2 + 1, adj_g, (n2 + 1) // 2)
            mask2 = (1 << n2) - 1
            for q in qks:
                q2 = q & mask2
                if ok0 and not can_lift_from_D2_subset(n2, adj2, c, q2, 0)[0]:
                    ok0 = False
                if ok1 and not can_lift_from_D2_subset(n2, adj2, c, q2, 1)[0]:
                    ok1 = False
            if not ok0 and not ok1:
                break
        if ok0 or ok1:
            names = ['none', '->x', 'x->', '<->']
            desc = f"c:{names[rels[0]]}, N+:{names[rels[1]]}, N-:{names[rels[2]]}, R:{names[rels[3]]}"
            print(f"  1v SURVIVOR on hard_with_c: [{desc}] n1_even={ok0}, n1_odd={ok1}")
