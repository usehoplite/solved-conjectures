import random
from itertools import combinations

# Let's check D_8 = (E_1 U C_3) v E_4 structure and also search for D1 v E_m
# with NO V1-QK and min_qk_sz >= 2 (or no disjoint pair)!
# Construct D_8 explicitly:
# V1 = {0} U {1,2,3} where 1->2->3->1 (C_3), 0 isolated in V1.
# V2 = {4,5,6,7} = E_4.
# Can we orient V1 -- V2 so that:
# - D is source-free
# - NO S1 <= V1 is in Q(D)
# - What are the QKs in V2?

def check_digraph(n, n1, out):
    full = (1 << n) - 1
    in_adj = [0]*n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_adj[v] |= (1 << u)
    if any(in_adj[i] == 0 for i in range(n)):
        return None
    def out_cl(S):
        res = S
        m = S
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            res |= out[u]
        return res
    # check v1 qks
    for mask in range(1, 1 << n1):
        # indep?
        ok = True
        for u in range(n1):
            if ((mask >> u) & 1) and (out[u] & mask):
                ok = False; break
        if not ok: continue
        if out_cl(out_cl(mask)) == full:
            return ("has_v1_qk", mask)
    n2 = n - n1
    v2_qks = []
    for mask in range(1, 1 << n2):
        S = mask << n1
        # indep in V2?
        ok = True
        for u in range(n2):
            if ((mask >> u) & 1) and (out[n1+u] & S):
                ok = False; break
        if not ok: continue
        if out_cl(out_cl(S)) == full:
            v2_qks.append(mask)
    return ("ok", v2_qks)

# Let's check D1 = E_1 U C_3 (n1=4) v E_4 (n2=4) with random orientations
rng = random.Random(42)
min_sz_2_examples = 0
no_disj = 0
for _ in range(50000):
    n1, n2 = 4, 4
    out = [0]*8
    out[1] |= 1<<2; out[2] |= 1<<3; out[3] |= 1<<1
    for i in range(n1):
        for j in range(n1, 8):
            if rng.random() < 0.35: out[i] |= 1<<j
            else: out[j] |= 1<<i
    res = check_digraph(8, 4, out)
    if res and res[0] == "ok":
        qks = res[1]
        msz = min(bin(q).count("1") for q in qks)
        disj = any((q1 & q2) == 0 for i, q1 in enumerate(qks) for q2 in qks[i+1:])
        if not disj:
            no_disj += 1
            print("NO DISJOINT PAIR in (E1 U C3) v E4!", qks)
        if msz >= 2:
            min_sz_2_examples += 1
            if min_sz_2_examples == 1:
                print("Example with min_qk_sz >= 2 in (E1 U C3) v E4: msz =", msz, "qks =", [bin(q) for q in qks])
                # Check if for EVERY QK S, V2\S is also a QK?
                all_comp = all((((1<<n2)-1) ^ q) in qks for q in qks if q != (1<<n2)-1)
                print("  Complement of every proper QK is a QK?", all_comp)
print(f"min_sz>=2 examples: {min_sz_2_examples}, no_disj: {no_disj}")
