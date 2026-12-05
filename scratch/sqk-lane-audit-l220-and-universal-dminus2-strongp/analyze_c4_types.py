# C4 proxy: 0=>1=>2=>3=>0, so arcs in B are 1->0, 2->1, 3->2, 0->3.
valid = []
for out_k in range(16):
    for in_k in range(16):
        adj = out_k | in_k
        if not (adj & 0b0101) or not (adj & 0b1010):
            continue
        ok = True
        for i in range(4):
            j = (i + 1) % 4
            if (in_k & (1 << i)) and (out_k & (1 << j)):
                ok = False
                break
        if ok:
            valid.append((in_k, out_k))

def rot(m, s):
    r = 0
    for i in range(4):
        if m & (1 << i):
            r |= 1 << ((i + s) % 4)
    return r

orbits = {}
for in_k, out_k in valid:
    canon = min((rot(in_k, s), rot(out_k, s)) for s in range(4))
    orbits.setdefault(canon, []).append((in_k, out_k))

print(f"Total valid (in_k, out_k) patterns: {len(valid)}, cyclic orbits: {len(orbits)}")
for (ik, ok_m), members in sorted(orbits.items()):
    ins = [i for i in range(4) if ik & (1 << i)]
    outs = [i for i in range(4) if ok_m & (1 << i)]
    cov_I0 = 1 if (ik & 0b0101) else 0
    cov_I1 = 1 if (ik & 0b1010) else 0
    # For each k, check what subset of B is covered by {k} or {k, b} (b non-adj to k)
    non_adj = [i for i in range(4) if not ((ik | ok_m) & (1 << i))]
    print(f"  B->k={str(ins):12s} k->B={str(outs):12s} | non_adj={str(non_adj):6s} | cov(I0,I1)=({cov_I0},{cov_I1}) | sz={len(members)}")
