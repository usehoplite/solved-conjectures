from itertools import combinations

def is_qr(d): return (d % 7) in (1, 2, 4)

# Vertices 1..6 of Paley_7
U6 = [1, 2, 3, 4, 5, 6]
trans3_all = []
for T in combinations(range(7), 3):
    a, b, c = T
    cyc = (is_qr(b-a) and is_qr(c-b) and is_qr(a-c)) or (is_qr(a-b) and is_qr(b-c) and is_qr(c-a))
    if not cyc:
        trans3_all.append(frozenset(T))
trans3_set = set(trans3_all)
trans3_U6 = [T for T in trans3_all if 0 not in T]
print(f"Transitive triples in U\\{{u_0}}: {len(trans3_U6)}")

# Check if a 4-vertex digraph (adj matrix 4x4) is out-KP (every nonempty induced subdigraph has an out-1-kernel)
def is_out_kp_4(arcs4):
    # arcs4: list of bitmasks out[0..3]
    for mask in range(1, 16):
        # check if induced subdigraph on mask has an out-1-kernel
        has_k = False
        sub = mask
        while sub:
            # check if sub is independent and 1-dominates mask
            indep = True
            dom = sub
            t = sub
            while t:
                v = (t & -t).bit_length() - 1
                t &= t - 1
                if arcs4[v] & sub:
                    indep = False
                    break
                dom |= (arcs4[v] & mask)
            if indep and dom == mask:
                has_k = True
                break
            sub = (sub - 1) & mask
        if not has_k:
            return False
    return True

min_safe = 100
zero_or_one = 0
fail_half_cover = 0
# Enumerate all 4^6 = 4096 arc patterns between r and U6
for pat in range(4**6):
    r_out = set()
    r_in = set()
    tmp = pat
    for u in U6:
        st = tmp & 3
        tmp >>= 2
        if st & 1: r_out.add(u)
        if st & 2: r_in.add(u)
    safe_A4 = []
    for T in trans3_U6:
        verts = [0] + list(T) # 0 represents r, 1..3 represent T
        arcs4 = [0, 0, 0, 0]
        for i in range(1, 4):
            if verts[i] in r_out: arcs4[0] |= (1 << i)
            if verts[i] in r_in:  arcs4[i] |= (1 << 0)
        for i in range(1, 4):
            for j in range(1, 4):
                if i != j and is_qr(verts[j] - verts[i]):
                    arcs4[i] |= (1 << j)
        if is_out_kp_4(arcs4):
            safe_A4.append(frozenset({0}) | T)
    if len(safe_A4) < min_safe:
        min_safe = len(safe_A4)
    if len(safe_A4) < 2:
        zero_or_one += 1
    # Check if SOME pair in safe_A4 completes with 2 trans-3 to exact 1/2 cover!
    ok = False
    for i in range(len(safe_A4)):
        for j in range(i + 1, len(safe_A4)):
            A1, A2 = safe_A4[i], safe_A4[j]
            need = [2 - (v in A1) - (v in A2) for v in range(7)]
            must = [v for v in range(7) if need[v] == 2]
            once = [v for v in range(7) if need[v] == 1]
            k = 3 - len(must)
            if k < 0: continue
            for c1 in combinations(once, k):
                T1 = frozenset(must + list(c1))
                T2 = frozenset(must + [v for v in once if v not in c1])
                if T1 in trans3_set and T2 in trans3_set:
                    ok = True
                    break
            if ok: break
        if ok: break
    if not ok:
        fail_half_cover += 1

print(f"Across ALL 4096 arc patterns between r and U\\{{u_0}}:")
print(f"  min # safe out-KP 4-sets {{r}} U T = {min_safe}/12")
print(f"  patterns with <2 safe 4-sets = {zero_or_one}/4096")
print(f"  patterns failing exact 2-pair + 2-trans3 1/2 cover = {fail_half_cover}/4096")
