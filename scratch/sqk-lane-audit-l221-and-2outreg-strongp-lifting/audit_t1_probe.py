#!/usr/bin/env python3
"""Quick probe for Target 1 (ModSub, SCC, SVD_HB+, DigonDel)."""

def add(adj, u, v):
    adj[u] |= (1 << v)

def is_sf(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                indeg[v] += 1
    return all(d >= 1 for d in indeg)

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

# 1. Test DigonDel counterexample!
adjH = [0] * 4
# 0=b, 1=a0, 2=u4, 3=v5
add(adjH, 0, 1)  # b -> a0
add(adjH, 1, 2)  # a0 -> u4
add(adjH, 1, 3)  # a0 -> v5
add(adjH, 2, 3); add(adjH, 3, 2)  # u4 <-> v5
add(adjH, 2, 0); add(adjH, 2, 1)  # u4 -> b, u4 -> a0
add(adjH, 3, 0)  # v5 -> b

spH = strong_p_pairs(4, adjH)
S0 = (1 << 0) | (1 << 1)
S1 = (1 << 0)
hb0 = all((q1 & S0) == 0 or (q2 & S0) == 0 for q1, q2 in spH)
hb1 = all((q1 & S1) == 0 or (q2 & S1) == 0 for q1, q2 in spH)
print(f"[DigonDel CE] H SF={is_sf(4, adjH)}, |SP(H)|={len(spH)}, S0 HB={hb0}, S1 HB={hb1}")

adjD = adjH + [0, 0]
add(adjD, 4, 5); add(adjD, 5, 4)  # digon 4 <-> 5
add(adjD, 1, 4)  # a0 -> 4
add(adjD, 4, 0)  # 4 -> b
add(adjD, 5, 0)  # 5 -> b

spD = strong_p_pairs(6, adjD)
q1_base, q2_base = (1 << 0), (1 << 2)
assert (q1_base, q2_base) in spH or (q2_base, q1_base) in spH
lifts = []
for q1, q2 in spD:
    if (q1 & 0xF) == q1_base and (q2 & 0xF) == q2_base:
        lifts.append((q1, q2))
    if (q2 & 0xF) == q1_base and (q1 & 0xF) == q2_base:
        lifts.append((q2, q1))
print(f"[DigonDel CE] D SF={is_sf(6, adjD)}, base pair (Q1={{0}}, Q2={{2}}) lifts: {lifts}, |SP(D)|={len(spD)}")

# 2. C3[C3, C3, 1] vs C3[C3, C3, C3]
def make_c3_lex(sizes):
    n = sum(sizes)
    adj = [0] * n
    offs = [0, sizes[0], sizes[0] + sizes[1]]
    for b in range(3):
        sz = sizes[b]
        o = offs[b]
        if sz == 3:
            add(adj, o, o + 1); add(adj, o + 1, o + 2); add(adj, o + 2, o)
        nb = (b + 1) % 3
        for u in range(o, o + sz):
            for v in range(offs[nb], offs[nb] + sizes[nb]):
                add(adj, u, v)
    return n, adj

n7, adj7 = make_c3_lex([3, 3, 1])
n9, adj9 = make_c3_lex([3, 3, 3])
print(f"[ModSub] C3[C3,C3,1] (7v): |SP|={len(strong_p_pairs(n7, adj7))}")
print(f"[ModSub] C3[C3,C3,C3] (9v): |SP|={len(strong_p_pairs(n9, adj9))}")

# 3. 10v SCC refutation: C2 -> (P7 + v)
adjP7 = [0] * 7
for i in range(7):
    for d in (1, 2, 4):
        add(adjP7, i, (i + d) % 7)
print(f"[SCC] P7: |SP|={len(strong_p_pairs(7, adjP7))}")

# Wait: if 8->7, 9->7, and 7 has N^+(7) = {0} (or empty in P7? No, to be 1 SCC P7+v must be SC!)
# Let's test all small patterns where P7+v is SC and has Strong-P, and C2 -> {7} (or C2 -> subset)
for out_mask in [1, 3, 7, 0x7F]:
    for in_mask in [1, 2, 0x7F]:
        adj8 = adjP7 + [0]
        for i in range(7):
            if (out_mask >> i) & 1:
                add(adj8, 7, i)
            if (in_mask >> i) & 1:
                add(adj8, i, 7)
        sp8 = strong_p_pairs(8, adj8)
        if not sp8:
            continue
        # C2 = {8,9} -> 7
        adj10 = adj8 + [0, 0]
        add(adj10, 8, 9); add(adj10, 9, 8)
        add(adj10, 8, 7); add(adj10, 9, 7)
        sp10 = strong_p_pairs(10, adj10)
        if len(sp10) == 0:
            print(f"[SCC] FOUND 10v C2->(P7+v) with 0 SP! out_mask={bin(out_mask)}, in_mask={bin(in_mask)}, |SP(P7+v)|={len(sp8)}")
            break
    else:
        continue
    break
