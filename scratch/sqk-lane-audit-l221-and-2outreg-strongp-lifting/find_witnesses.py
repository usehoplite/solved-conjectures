#!/usr/bin/env python3
"""Find exact small witnesses for Target 1.3 (6v Delta-<=2 naive digon lift CE) and Target 3."""
from itertools import combinations

def add(adj, u, v):
    adj[u] |= (1 << v)

def all_qks(n, adj):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        ok = True
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            if adj[u] & mask:
                ok = False
                break
            m ^= lb
        if not ok:
            continue
        n1 = mask
        m = mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            n1 |= adj[u]
            m ^= lb
        n2 = n1
        m = n1 & ~mask
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            n2 |= adj[u]
            m ^= lb
        if n2 == full:
            qks.append((mask, n1))
    return qks

def strong_p_pairs(n, adj):
    qks = all_qks(n, adj)
    full = (1 << n) - 1
    pairs = []
    for i in range(len(qks)):
        q1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            q2, c2 = qks[j]
            if (q1 & q2) == 0 and (c1 | c2) == full:
                pairs.append((q1, q2))
    return pairs

def mask_to_set(m):
    return sorted(i for i in range(16) if (m >> i) & 1)

# 1. 6v Delta^- <= 2 refutation of naive D - {0, 1} digon lift:
# Digon 0 <-> 1, H = D - {0,1} = C4 (2->3->4->5->2), Delta^- <= 2!
# Let 2 -> 0, 4 -> 1 (so d^-(0)=2, d^-(1)=2), and 0 -> 3, 1 -> 5 (so d^-(3)=2, d^-(5)=2, d^-(2)=1, d^-(4)=1)!
# Check Strong-P pair on H = C4: Q1={2,4}, Q2={3,5}!
# Wait: Q1={2,4} hits A0={2} and A1={4}, so Q1 1-covers BOTH 0 and 1!
# What about Q2={3,5}? Q2 hits B0={3} and B1={5}!
# Does Q2={3,5} 2-reach 0? 3->4->1 (2-reaches 1!), 5->2->0 (2-reaches 0!) -- oops, it 2-reaches both!
# Instead: let 2 -> 0, 2 -> 1? No, let 0 -> 2, 1 -> 4, and 3 -> 0?
# Check: H = C4 (2->3->4->5->2):
#   0 <-> 1
#   3 -> 0 (A0 = {3}), A1 = empty (so d^-(0)=2, d^-(1)=1)
#   0 -> 2, 1 -> 4 (B0 = {2}, B1 = {4}; d^-(2)=2, d^-(4)=2, d^-(3)=1, d^-(5)=1 => Delta^- <= 2!)
# Now take Strong-P pair on H: Q1 = {2, 4}, Q2 = {3, 5}!
#   Q1 = {2, 4} hits B0={2} AND B1={4}, misses A0={3} and A1={}!
#   So neither 0 nor 1 can be added to Q1!
#   Does Q1 = {2, 4} 2-reach 1?!
#     2 -> 3 -> 0 (dist 2 to 0), 2 -> 3 -> 0 -> 1 (dist 3 to 1)!!
#     4 -> 5 -> 2 (no path to 1 in <=2 steps)!!
#   So Q1 = {2, 4} CANNOT lift to ANY Strong-P pair on D!!
adj6 = [0] * 6
add(adj6, 0, 1); add(adj6, 1, 0)  # digon 0 <-> 1
add(adj6, 2, 3); add(adj6, 3, 4); add(adj6, 4, 5); add(adj6, 5, 2)  # H = C4
add(adj6, 3, 0)  # A0 = {3}
add(adj6, 0, 2)  # B0 = {2}
add(adj6, 1, 4)  # B1 = {4}

indegs = [sum((adj6[u] >> v) & 1 for u in range(6)) for v in range(6)]
spD6 = strong_p_pairs(6, adj6)
q1_b = (1 << 2) | (1 << 4)
q2_b = (1 << 3) | (1 << 5)
lifts6 = [(a, b) for a, b in spD6 if ((a & 0b111100) == q1_b and (b & 0b111100) == q2_b) or ((b & 0b111100) == q1_b and (a & 0b111100) == q2_b)]
print(f"[6v Naive DigonDel CE] indegs={indegs} (Delta-={max(indegs)}), lifts of ({{2,4}},{{3,5}})={lifts6}, |SP(D)|={len(spD6)}")

# 2. Find an n=5 oriented SC Delta+<=2 witness where some QK has NO Strong-P mate!
# Quick search over n=5
opts5 = [[] for _ in range(5)]
for u in range(5):
    for v in range(5):
        if v != u: opts5[u].append(1 << v)
    for v in range(5):
        if v != u:
            for w in range(v + 1, 5):
                if w != u: opts5[u].append((1 << v) | (1 << w))

def is_sc(n, adj):
    full = (1 << n) - 1
    for rev in (False, True):
        vis = 1; q = 1
        while q:
            nxt = 0
            for u in range(n):
                if (q >> u) & 1:
                    if not rev: nxt |= adj[u]
                    else:
                        for x in range(n):
                            if (adj[x] >> u) & 1: nxt |= (1 << x)
            q = nxt & ~vis; vis |= q
        if vis != full: return False
    return True

found5 = False
for m0 in (1 << 1, (1 << 1) | (1 << 2)):
    for m1 in opts5[1]:
        if (m0 & 2) and (m1 & 1): continue
        for m2 in opts5[2]:
            if ((m0 & 4) and (m2 & 1)) or ((m1 & 4) and (m2 & 2)): continue
            for m3 in opts5[3]:
                if ((m0 & 8) and (m3 & 1)) or ((m1 & 8) and (m3 & 2)) or ((m2 & 8) and (m3 & 4)): continue
                for m4 in opts5[4]:
                    if ((m0 & 16) and (m4 & 1)) or ((m1 & 16) and (m4 & 2)) or ((m2 & 16) and (m4 & 4)) or ((m3 & 16) and (m4 & 8)): continue
                    adj = [m0, m1, m2, m3, m4]
                    if not is_sc(5, adj): continue
                    qks = all_qks(5, adj)
                    full = 31
                    for q1, c1 in qks:
                        if not any((q1 & q2) == 0 and (c1 | c2) == full for q2, c2 in qks):
                            arcs = [(u, v) for u in range(5) for v in range(5) if (adj[u] >> v) & 1]
                            print(f"[T3 n=5 Witness] arcs={arcs}, bad Q0={mask_to_set(q1)}, N+[Q0]={mask_to_set(c1)}, |QKs|={len(qks)}, |SP|={len(strong_p_pairs(5, adj))}")
                            found5 = True
                            break
                    if found5: break
                if found5: break
            if found5: break
        if found5: break
    if found5: break

# 3. Verify our n=6 allMaxCov witness: let's inspect the n=6 witness from earlier or find an allMaxCov one
adj6_t3 = [0] * 6
for u, v in [(0,1),(1,2),(1,3),(2,3),(3,0),(3,4),(4,1),(4,5),(5,1)]:
    add(adj6_t3, u, v)
qks6 = all_qks(6, adj6_t3)
max_cov = max(bin(c).count('1') for _, c in qks6)
print(f"[T3 n=6 earlier] max_cov={max_cov}:")
for q, c in qks6:
    has_m = any((q & q2) == 0 and (c | c2) == 63 for q2, c2 in qks6)
    if not has_m or bin(c).count('1') == max_cov:
        print(f"  Q={mask_to_set(q)}, N+[Q]={mask_to_set(c)} (cov={bin(c).count('1')}), has_mate={has_m}")
