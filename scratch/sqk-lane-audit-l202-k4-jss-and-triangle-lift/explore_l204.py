import random
from fractions import Fraction

def all_qks(n, out_adj):
    in_adj = [0] * n
    for u in range(n):
        m = out_adj[u]
        while m:
            b = m & -m
            v = b.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= b
    full = (1 << n) - 1
    qks = []
    def bt(idx, cur, forbid):
        if idx == n:
            c1 = cur
            m = cur
            while m:
                b = m & -m
                u = b.bit_length() - 1
                c1 |= out_adj[u]
                m ^= b
            c2 = c1
            m = c1
            while m:
                b = m & -m
                u = b.bit_length() - 1
                c2 |= out_adj[u]
                m ^= b
            if c2 == full:
                qks.append((cur, c1))
            return
        bt(idx + 1, cur, forbid)
        if not ((forbid >> idx) & 1):
            bt(idx + 1, cur | (1 << idx), forbid | out_adj[idx] | in_adj[idx])
    bt(0, 0, 0)
    return qks

def count_sp_and_ks(n, out_adj, Kmask):
    full = (1 << n) - 1
    qks = all_qks(n, out_adj)
    sp = 0
    ks = 0
    for i in range(len(qks)):
        q1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            q2, c2 = qks[j]
            if (q1 & q2) == 0 and (c1 | c2) == full:
                sp += 1
                if ((q1 | q2) & Kmask) == Kmask:
                    ks += 1
    return qks, sp, ks

def is_oriented(n, out):
    for u in range(n):
        for v in range(u + 1, n):
            if ((out[u] >> v) & 1) and ((out[v] >> u) & 1):
                return False
    return True

def is_sc(n, out):
    for s in range(n):
        seen = 1 << s
        stack = [s]
        while stack:
            u = stack.pop()
            m = out[u] & ~seen
            while m:
                b = m & -m
                v = b.bit_length() - 1
                seen |= b
                stack.append(v)
                m ^= b
        if seen != (1 << n) - 1:
            return False
    return True

def is_source_free(n, out):
    in_mask = 0
    for u in range(n):
        in_mask |= out[u]
    return in_mask == (1 << n) - 1

def is_irredundant_kernel(n, out, Kmask):
    # K independent and N^+[K] = V
    c1 = Kmask
    for u in range(n):
        if (Kmask >> u) & 1:
            if out[u] & Kmask:
                return False
            c1 |= out[u]
    if c1 != (1 << n) - 1:
        return False
    # Check no proper subset is an out-kernel
    for u in range(n):
        if (Kmask >> u) & 1:
            sub = Kmask ^ (1 << u)
            sc1 = sub
            for v in range(n):
                if (sub >> v) & 1:
                    sc1 |= out[v]
            if sc1 == (1 << n) - 1:
                return False
    return True

# 1. Build D14 from L200_n8 by replacing vertex 7 with P7
def build_D14():
    # K = {0,1,2,3}, C3 = {4,5,6}, P7 = {7..13}
    n = 14
    out = [0] * n
    out[0] |= (1 << 4)
    out[1] |= (1 << 5)
    out[2] |= (1 << 6)
    for v in range(7, 14):
        out[3] |= (1 << v)
        out[v] |= (1 << 3)
    out[4] |= (1 << 0) | (1 << 3) | (1 << 5)
    out[5] |= (1 << 1) | (1 << 3) | (1 << 6)
    out[6] |= (1 << 2) | (1 << 3) | (1 << 4)
    # Paley P7 on 7..13: i -> j if (j-i)%7 in {1,2,4}
    for i in range(7):
        for d in (1, 2, 4):
            out[7 + i] |= (1 << (7 + (i + d) % 7))
    return out

d14 = build_D14()
qks14, sp14, ks14 = count_sp_and_ks(14, d14, 0b1111)
print(f"D14: SF={is_source_free(14, d14)}, irredK={is_irredundant_kernel(14, d14, 0b1111)}, SC={is_sc(14, d14)}, |QKs|={len(qks14)}, SP={sp14}")

# 2. Inspect L200_n12 oriented witness
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
print("\nL200_n12:")
for u in range(12):
    print(f"  {u} -> {[v for v in range(12) if (w12[u]>>v)&1]}")
qks12, sp12, ks12 = count_sp_and_ks(12, w12, 0b1111)
print(f"  ori={is_oriented(12, w12)}, SF={is_source_free(12, w12)}, irredK={is_irredundant_kernel(12, w12, 0b1111)}, |QKs|={len(qks12)}, SP={sp12}, KS={ks12}")

# 3. Build D18_ori_SC: replace hub's private vertex in an oriented version of D14 with P7!
# In D14, the digons are: (0,4), (1,5), (2,6), and (3, P7).
# To make oriented:
# - 0->4 becomes 0->7->4? No, to orient 0<->4 without changing QKs:
#   For 0,1,2: 0->5 (instead of 0->4!), 1->6, 2->4!
#   CHECK THAT!
#   If 0->5, 1->6, 2->4, and 4->0, 5->1, 6->2, and 4->5->6->4:
#   Wait: is that oriented?! YES! No digons between {0,1,2} and {4,5,6}!
#   And for 3 and P7: 3->P7, and P7->u->3 (one extra vertex u? Wait: if P7->u->3, then u is in A3, so 3 in Q blocks u, NOT P7! To make 3 in Q block P7, we just need 3->P7! Because 3->v ALSO blocks v from Q!)
#   Wait: if 3->P7 (only one-way!), and 4,5,6->3, then 3 in Q STILL blocks 4,5,6 AND P7!!
#   Let's test 14-vertex ORIENTED D14_ori!!
def build_D14_ori():
    n = 14
    out = [0] * n
    out[0] |= (1 << 5)
    out[1] |= (1 << 6)
    out[2] |= (1 << 4)
    for v in range(7, 14):
        out[3] |= (1 << v)
    out[4] |= (1 << 0) | (1 << 3) | (1 << 5)
    out[5] |= (1 << 1) | (1 << 3) | (1 << 6)
    out[6] |= (1 << 2) | (1 << 3) | (1 << 4)
    for i in range(7):
        for d in (1, 2, 4):
            out[7 + i] |= (1 << (7 + (i + d) % 7))
    return out

d14o = build_D14_ori()
qks14o, sp14o, _ = count_sp_and_ks(14, d14o, 0b1111)
print(f"D14_ori: ori={is_oriented(14, d14o)}, SF={is_source_free(14, d14o)}, irredK={is_irredundant_kernel(14, d14o, 0b1111)}, SC={is_sc(14, d14o)}, |QKs|={len(qks14o)}, SP={sp14o}")

# To make D14_ori STRONGLY CONNECTED (P7 needs an arc back to {4,5,6} or K without creating SP!):
# Wait: if P7 -> x -> 3? No, x would need to be covered by K.
# What if we add a single vertex x (n=15) with 3 -> x (Wait: 0->x, P7->x, x->4)? Let's test!
def build_D15_ori_SC():
    # K={0,1,2,3}, C3={4,5,6}, P7={7..13}, x=14?
    # Wait: if P7 -> 0? No, 0 is in K, then v in P7 would be in A0, allowing {v, 5} to hit 0,1,3 (missing 2).
    # Actually if P7 -> 0,1,2? No. What if P7 -> x and x -> 3, with 0,1,2 -> x? No, x->3 blocks 3.
    # Wait: what if P7 -> x, 3 -> P7, and x -> 3, AND 0->x? Let's test!
    # Wait: if 4,5,6 -> 3 -> P7 -> x -> 4? Then x in N^+(P7) and x -> 4 -> 0,3,5!
    # Let's test n=15 with 3->P7, P7->14, 14->3, 2->14?
    # No, to make it SC, we need a path from P7 back to {0,1,2,3,4,5,6}.
    # Notice 3 -> P7 already reaches P7 from {0,1,2,3,4,5,6} (since 0->5->1->6->2->4->3->P7 is a Hamiltonian cycle on 0..6!).
    # So we ONLY need an arc from P7 to {0,1,2,3,4,5,6} — wait: an arc from P7 to 3 is forbidden (3->P7 is already there, oriented!).
    # What about P7 -> u -> 3 where 3 does NOT go to u, instead 0,1,2 -> u, and u -> 3?
    # Then 0,1,2->u->3->P7->u is SC!
    n = 15
    out = build_D14_ori() + [0]
    # u = 14: 0->14, 1->14, 2->14, P7->14, 14->3
    out[0] |= (1 << 14)
    out[1] |= (1 << 14)
    out[2] |= (1 << 14)
    for v in range(7, 14):
        out[v] |= (1 << 14)
    out[14] |= (1 << 3)
    return out

d15o = build_D15_ori_SC()
qks15o, sp15o, _ = count_sp_and_ks(15, d15o, 0b1111)
print(f"D15_ori_SC: ori={is_oriented(15, d15o)}, SF={is_source_free(15, d15o)}, irredK={is_irredundant_kernel(15, d15o, 0b1111)}, SC={is_sc(15, d15o)}, |QKs|={len(qks15o)}, SP={sp15o}")

# 4. Build pairwise-disjoint oriented D10_disj_ori and D17_disj_ori!
# K = {0,1,2,3}. A0={4}, A1={5}, A2={6} with 4->5->6->4.
# To make A3 disjoint from {4,5,6}: put A3 = {7, 8, 9} with 4,5,6 -> {7,8,9}?
# Wait: if 4->7, 5->8, 6->9? No, if 4,5,6 ALL have arcs to 7,8,9, then {4} 2-covers 3 via 4->7->3!
# Instead, put {7,8,9} -> {4,5,6} (one-way!) so NO vertex in {4,5,6} can be with {7,8,9}!
# Wait: if 7->4,5,6, then {7} 1-covers 4,5,6 and 2-covers 0,1,2 AND 7->3 1-covers 3 -> QK disjoint from K!
# To stop {7} from 2-covering 0,1,2: make 7->4, 5->7, 6->7? No, then 5->7->3 2-covers 3!
# AHA! Let's think: for pairwise-disjoint A0, A1, A2, A3, we only need A3 = {7} (size 1!),
# and 7 -> 4, 7 -> 5? No: 4 -> 5 -> 6 -> 4, and for 7 in A3:
# If 4->7, 5->7, 6->7: then {4} 2-covers 3 (4->7->3) and 1 (4->5->1), misses 2 (dist 3).
# And 3 in Q blocks 7, NOT 4,5,6!
# Wait: if 4,5,6 -> 7, then {0, 3, 5}? 0->5? No, 5->7->3!
# Let's check: how did Lane 202 block 3 in Q for pairwise-disjoint A_i?
# If 3 -> 4, 5, 6 (out-arcs from 3 to 4,5,6!!), then 3 in Q STILL blocks 4, 5, 6!
# AND A3 = {7} is DISJOINT from {4, 5, 6}!!
# OH!! 3 -> {4, 5, 6} does NOT put {4, 5, 6} into A3 = N^-(3)!!
def build_disj_ori_test():
    # K={0,1,2,3}, A0={4}, A1={5}, A2={6}, A3={7}, plus P7={8..14} (n=15!)
    # 0->5, 1->6, 2->4, 3->4,5,6, P7; 4->5->6->4; 4->0, 5->1, 6->2; 7->3, 7->4? Wait:
    # If 7 is non-adj to 4,5,6: then {4, 7} hits 0, 3, and 4->5->1 misses 2.
    # Wait: if 4,5,6 -> 7 (oriented!), then 7->3 means 4->7->3!
    # Wait: what covers 7 from K? 0->7, 1->7, 2->7!
    # Let's test n=8 (without P7) and n=15 (with P7)!
    n = 15
    out = [0] * n
    out[0] |= (1 << 5) | (1 << 7)
    out[1] |= (1 << 6) | (1 << 7)
    out[2] |= (1 << 4) | (1 << 7)
    out[3] |= (1 << 4) | (1 << 5) | (1 << 6)
    for v in range(8, 15):
        out[3] |= (1 << v)
    out[4] |= (1 << 0) | (1 << 5) | (1 << 7)
    out[5] |= (1 << 1) | (1 << 6) | (1 << 7)
    out[6] |= (1 << 2) | (1 << 4) | (1 << 7)
    out[7] |= (1 << 3)
    for i in range(7):
        for d in (1, 2, 4):
            out[8 + i] |= (1 << (8 + (i + d) % 7))
    return out

d15d = build_disj_ori_test()
qks15d, sp15d, ks15d = count_sp_and_ks(15, d15d, 0b1111)
print(f"D15_disj_ori: ori={is_oriented(15, d15d)}, SF={is_source_free(15, d15d)}, irredK={is_irredundant_kernel(15, d15d, 0b1111)}, |QKs|={len(qks15d)}, SP={sp15d}, KS={ks15d}")
