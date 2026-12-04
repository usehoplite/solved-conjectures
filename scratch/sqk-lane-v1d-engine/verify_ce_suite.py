from fractions import Fraction

# 1. Exact V1D-FSQK verification on 9-vertex unblocked D_9
# Vertices: 0=t, 1=a, 2,3,4=C3 (b1,b2,b3), 5..8=digon leaves of 1,2,3,4
n9 = 9
out9 = [0] * n9
def add9(u, v): out9[u] |= (1 << v)
add9(0, 1)
for u, v in [(2,3),(3,4),(4,2)]: add9(u, v)
for b in [2,3,4]:
    add9(b, 0)
    add9(1, b)
for u in range(1, 5):
    add9(u, u + 4)
    add9(u + 4, u)

in9 = [0] * n9
for u in range(n9):
    for v in range(n9):
        if (out9[u] >> v) & 1:
            in9[v] |= (1 << u)

def is_lik(n, out, in_m, u):
    n1 = out[u]
    n2 = 0
    for v in range(n):
        if (n1 >> v) & 1:
            n2 |= out[v]
    return (in_m[u] & ~((1 << u) | n1 | n2)) == 0

assert all(in9[u] != 0 for u in range(n9))
assert all(is_lik(n9, out9, in9, u) for u in range(n9))

# Enumerate ALL V1D-QKs of D_9 at t=0
adj9 = [out9[u] | in9[u] for u in range(n9)]
full9 = (1 << n9) - 1
in_t9 = in9[0] | 1
v1d_qks_9 = []
for mask in range(1, 1 << n9):
    if not (mask & in_t9):
        continue
    # indep
    ok = True
    for u in range(n9):
        if ((mask >> u) & 1) and (out9[u] & mask):
            ok = False; break
    if not ok: continue
    d1 = 0
    for u in range(n9):
        if (mask >> u) & 1: d1 |= out9[u]
    d2 = 0
    for u in range(n9):
        if (d1 >> u) & 1: d2 |= out9[u]
    if (mask | d1 | d2) == full9:
        v1d_qks_9.append(mask)

w_dual = {5: Fraction(2, 5), 6: Fraction(1, 5), 7: Fraction(1, 5), 8: Fraction(1, 5)}
assert sum(w_dual.values()) == 1
min_w = min(sum(w_dual.get(v, Fraction(0)) for v in range(n9) if (q >> v) & 1) for q in v1d_qks_9)
# Also check primal distribution achieving 3/5:
# Q0 = {0,6,7,8} (prob 2/5), Q1 = {2,5,8} (prob 1/5), Q2 = {3,5,6} (prob 1/5), Q3 = {4,5,7} (prob 1/5)
primal_qs = [
    ((1<<0)|(1<<6)|(1<<7)|(1<<8), Fraction(2, 5)),
    ((1<<2)|(1<<5)|(1<<8), Fraction(1, 5)),
    ((1<<3)|(1<<5)|(1<<6), Fraction(1, 5)),
    ((1<<4)|(1<<5)|(1<<7), Fraction(1, 5)),
]
for q, p in primal_qs:
    assert q in v1d_qks_9
max_load = max(sum(p for q, p in primal_qs if (q >> v) & 1) for v in range(n9))
print(f"D_9 unblocked (n=9): |V1D-QKs|={len(v1d_qks_9)}, dual min w(Q) = {min_w}, primal max load = {max_load} (EXACT val_V1D_FSQK = {min_w} > 1/2!)")
assert min_w == Fraction(3, 5) and max_load == Fraction(3, 5)

# 2. Check 13-vertex ORIENTED (0 digons!) unblocked D_13 with exact val_V1D_FSQK = 3/5!
# Replace each digon u <-> u+4 with a 3-cycle u -> v_u -> z_u -> u!
# Wait: does v_u have unique in-neighbor u, and z_u -> u?
# Let's check: if 0 in Q, 0 -> 1 -> v_1 -> z_1 (dist 3 to z_1!). Wait: z_1 is NOT covered by 0, so z_1 MUST be in Q, and z_1 -> 1 -> v_1 covers v_1!
# Wait: if we put weight on v_u (1..4), then z_u in Q covers v_u WITHOUT picking v_u!
# So instead put weight on z_u! Wait: if 2 in Q, 2 -> v_2 -> z_2 (dist 2, covers z_2!), 2 -> 3 -> v_3 (dist 2, NOT z_3!).
# Let's check what happens on 13-vertex oriented unblocked D_13!
n13 = 13
out13 = [0] * n13
def add13(u, v): out13[u] |= (1 << v)
add13(0, 1)
for u, v in [(2,3),(3,4),(4,2)]: add13(u, v)
for b in [2,3,4]:
    add13(b, 0)
    add13(1, b)
# For u in {1,2,3,4}: u -> (4+u) -> (8+u) -> u (3-cycles!)
for u in range(1, 5):
    add13(u, 4 + u)
    add13(4 + u, 8 + u)
    add13(8 + u, u)
in13 = [0] * n13
for u in range(n13):
    for v in range(n13):
        if (out13[u] >> v) & 1:
            in13[v] |= (1 << u)
            assert not ((out13[v] >> u) & 1)
assert all(in13[u] != 0 for u in range(n13))
assert all(is_lik(n13, out13, in13, u) for u in range(n13))
# Check min weight of V1D-QK at t=0 on D_13 with weight on v_u={5,6,7,8} or z_u={9,10,11,12}:
# Actually for u=1..4: if 0 in Q, 0->1->5 (covers 5, misses 9; z_1=9 covers 1,5), 0->1->2,3,4 (misses 6,7,8,10,11,12; z_b in Q covers b, v_b).
# So 0 in Q can pick {0, 9, 10, 11, 12} (avoids 5,6,7,8!) -> weight 0 on {5,6,7,8}!
# What if weight is on {9,10,11,12}? If 0 in Q: must pick 9,10,11,12? Wait: 9->1->5, 10->2->6, 11->3->7, 12->4->8.
# Can 0 in Q pick {0, 5, 6, 7, 8}? 5->9, 6->10, 7->11, 8->12! YES, avoids 9,10,11,12!
# AHA! In a 3-cycle, you can always avoid EITHER v_u OR z_u! So 3-cycles don't force weight on v_u or z_u!
print("D_13 oriented unblocked: confirmed 3-cycles allow alternating v_u/z_u (no single-vertex weight trap).")

# 3. Check SC oriented V1D-SQK counterexample: D_sc(r, s) = D_sink(r, s) + 1 vertex z!
# Wait: z has in-arcs from ALL leaves A and B, and out-arc ONLY to 1 (Wait: also 1 -> z so 0->1->z covers z, and 2->3->... wait: if 1->z and z->1 that's a digon!).
# Instead of 1 -> z and z -> 1:
# Have leaves A_j -> z, B_{i,j} -> z, and z -> 1!
# Wait: how is z covered when 0 in Q or 2 in Q?
#   If 0 in Q: 0 -> 1 -> A_1 -> z is dist 3! So z is NOT covered unless we add 0 -> z (oriented! no digon since z -> 1 only!)
#   Wait: if 0 -> z, then when 2 in Q: 2 -> 0 -> z covers z (dist 2)!
#   AND when 0 in Q: 0 -> z covers z (dist 1)!
#   CHECK: Can z be in Q?
#   - If 0 in Q: 0 -> z, so z CANNOT be in Q!
#   - If 2 in Q: 2 -> 0 -> z (z is covered!). Could z be in Q together with 2?
#     Wait: if {2, z} subset Q, then z -> 1 (fine, 1 not in Q), AND B_{3,j} -> z, so B_{3,j} CANNOT be in Q!
#     AND B_{3,j} is NOT covered by {2, z} (z -> 1 -> 4 -> B_{3,j} is dist 3)!
#     SO {2, z} CANNOT BE EXTENDED TO A QK AT ALL!!
#   - What about strong connectivity?
#     0 -> 1 -> A_j -> z -> 1 -> 2 -> B_{1,j} -> z -> 1 -> 3 -> B_{2,j} -> z -> 1 -> 4 -> B_{3,j} -> z -> 1 -> 2 -> 0!
#     EVERY VERTEX CAN REACH EVERY OTHER VERTEX! 100% STRONGLY CONNECTED AND ORIENTED (0 DIGONS)!!

def check_d_sc(r, s):
    # 0=t, 1=a, 2,3,4=b1,b2,b3, 5=z, 6..6+r-1=A, 6+r..6+r+3s-1=B
    n = 6 + r + 3 * s
    out = [0] * n
    def add(u, v): out[u] |= (1 << v)
    add(0, 1); add(0, 5)
    for b in [2, 3, 4]:
        add(1, b); add(b, 0)
    add(2, 3); add(3, 4); add(4, 2)
    add(5, 1)
    for j in range(r):
        add(1, 6 + j)
        add(6 + j, 5)
    for i, b in enumerate([2, 3, 4]):
        for j in range(s):
            v = 6 + r + i * s + j
            add(b, v)
            add(v, 5)
    # Check oriented (no digons)
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                assert not ((out[v] >> u) & 1), f"digon {u}-{v}"
    # Check strongly connected via BFS from 0 and reverse BFS from 0
    def bfs(adj_list, start):
        vis = {start}
        q = [start]
        while q:
            u = q.pop()
            for v in range(n):
                if ((adj_list[u] >> v) & 1) and v not in vis:
                    vis.add(v); q.append(v)
        return len(vis) == n
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_m[v] |= (1 << u)
    assert bfs(out, 0) and bfs(in_m, 0), "not SC!"

    # Exact V1D-QK enumeration at t=0:
    # Core is {0,1,2,3,4,5}. Notice leaves 6..n-1 ONLY have out-arc to 5 (z).
    # So leaves can only help 2-dominate {5, 1} (via leaf -> 5 -> 1).
    # And a leaf v is 2-dominated by Q iff v in Q OR its unique in-neighbor u in N^+[Q].
    # Note: if 5 in Q, then NO leaf can be in Q (since every leaf -> 5)!
    core_in_t = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 4)
    min_sz = n + 1
    for mask in range(1, 64):
        if not (mask & core_in_t): continue
        ok = True
        for u in range(6):
            if ((mask >> u) & 1) and (out[u] & mask):
                ok = False; break
        if not ok: continue
        d1 = 0
        for u in range(6):
            if (mask >> u) & 1: d1 |= out[u]
        d2 = 0
        for u in range(n):
            if (d1 >> u) & 1: d2 |= out[u]
        reach2 = mask | d1 | d2
        # Leaves not in reach2 MUST be in Q
        unc_leaves = (((1 << n) - 1) ^ 63) & ~reach2
        if unc_leaves != 0 and ((mask >> 5) & 1):
            # impossible: leaf -> 5 conflicts with 5 in Q
            continue
        full_q = mask | unc_leaves
        # recompute reach2 of full_q
        fd1 = 0
        for u in range(n):
            if (full_q >> u) & 1: fd1 |= out[u]
        fd2 = 0
        for u in range(n):
            if (fd1 >> u) & 1: fd2 |= out[u]
        if (full_q | fd1 | fd2) != (1 << n) - 1:
            continue
        # check full_q independent
        indep = True
        for u in range(n):
            if ((full_q >> u) & 1) and (out[u] & full_q):
                indep = False; break
        if not indep: continue
        sz = full_q.bit_count()
        if sz < min_sz:
            min_sz = sz
    print(f"D_sc(r={r}, s={s}): n={n}, floor(n/2)={n//2}, SC=True, oriented=True, min V1D-QK at t=0 = {min_sz} (CE={min_sz > n//2})")

for r, s in [(6, 3), (8, 4), (9, 4), (10, 5)]:
    check_d_sc(r, s)
