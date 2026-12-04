from fractions import Fraction

# 1. Check all n=5 oriented source-free alpha<=2 digraphs with NO kings:
#    do they all have two disjoint QKs in H+ (i.e. Q1 cap Q2 = 0 and N+[Q1] u N+[Q2] = V)?
pairs = [(u, v) for u in range(5) for v in range(u + 1, 5)]
kf_cnt = 0
kf_nodisj_hp = 0
all_a2_nodisj_hp = 0
for mask in range(3**10):
    out = [0] * 5
    in_m = [0] * 5
    m = mask
    for u, v in pairs:
        st = m % 3; m //= 3
        if st == 1: out[u] |= (1 << v); in_m[v] |= (1 << u)
        elif st == 2: out[v] |= (1 << u); in_m[u] |= (1 << v)
    if any(x == 0 for x in in_m):
        continue
    adj = [out[u] | in_m[u] | (1 << u) for u in range(5)]
    has_ind3 = False
    for a in range(5):
        for b in range(a + 1, 5):
            if (adj[a] >> b) & 1: continue
            for c in range(b + 1, 5):
                if not ((adj[a] >> c) & 1) and not ((adj[b] >> c) & 1):
                    has_ind3 = True; break
            if has_ind3: break
        if has_ind3: break
    if has_ind3: continue

    full = 31
    def closed_out(S):
        r = S
        for u in range(5):
            if (S >> u) & 1: r |= out[u]
        return r
    def two_out(S):
        n1 = 0
        for u in range(5):
            if (S >> u) & 1: n1 |= out[u]
        n2 = 0
        for u in range(5):
            if (n1 >> u) & 1: n2 |= out[u]
        return S | n1 | n2

    qks = []
    has_king = False
    for u in range(5):
        if two_out(1 << u) == full:
            qks.append(1 << u)
            has_king = True
    for u in range(5):
        for v in range(u + 1, 5):
            if not ((adj[u] >> v) & 1):
                q = (1 << u) | (1 << v)
                if two_out(q) == full:
                    qks.append(q)

    has_disj_hp = False
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (closed_out(qks[i]) | closed_out(qks[j])) == full:
                has_disj_hp = True; break
        if has_disj_hp: break

    if not has_disj_hp:
        all_a2_nodisj_hp += 1
    if not has_king:
        kf_cnt += 1
        if not has_disj_hp:
            kf_nodisj_hp += 1

print(f"n=5 oriented alpha<=2: all_nodisj(H+)={all_a2_nodisj_hp}, kingfree_cnt={kf_cnt}, kingfree_nodisj(H+)={kf_nodisj_hp}")
