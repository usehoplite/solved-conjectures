import random
from fractions import Fraction
from probe_target1_3 import is_1okp, check_hdlottery_minus_v, all_qks

# 1. Check ALL 4-vertex oriented SC digraphs for HDLottery and HDLottery_{-v}
def is_sc(adj, n):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            for v in range(n):
                if ((adj[u] >> v) & 1) and not ((vis >> v) & 1):
                    vis |= (1 << v)
                    q.append(v)
        if vis != (1 << n) - 1:
            return False
    return True

edges = [(i, j) for i in range(4) for j in range(i+1, 4)]
sc_fail_hd = []
for code in range(3**6):
    adj = [0]*4
    tmp = code
    for u, v in edges:
        r = tmp % 3
        tmp //= 3
        if r == 1: adj[u] |= (1 << v)
        elif r == 2: adj[v] |= (1 << u)
    if not is_sc(adj, 4):
        continue
    # check if any v fails HDLottery_{-v} with cap_v_half=True (necessary for full HDLottery)
    vals_cap = [check_hdlottery_minus_v(adj, 4, v, cap_v_half=True)[1] for v in range(4)]
    vals_nocap = [check_hdlottery_minus_v(adj, 4, v, cap_v_half=False)[1] for v in range(4)]
    if min(vals_cap) < Fraction(1, 2):
        sc_fail_hd.append((tuple(adj), vals_cap, vals_nocap))

print(f"4-vertex oriented SC failing cap_v_half=True: {len(sc_fail_hd)}")
if sc_fail_hd:
    adj, vc, vnc = sc_fail_hd[0]
    print("  Example:", adj, "cap:", vc, "nocap:", vnc)
    print("  Min nocap over all 4v SC:", min(min(x[2]) for x in sc_fail_hd))

# 2. Inspect a 1-OKP digraph where cap_v_half=True fails
rng = random.Random(197)
shown = 0
for trial in range(500):
    n = rng.randint(3, 6)
    p = rng.choice([0.25, 0.4, 0.55, 0.7])
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < p:
                adj[u] |= (1 << v)
    has_in = 0
    for u in range(n):
        has_in |= adj[u]
    if has_in != (1 << n) - 1:
        continue
    if not is_1okp(adj, n):
        continue
    for v in range(n):
        st2, val2, _, _ = check_hdlottery_minus_v(adj, n, v, cap_v_half=True)
        if st2 != "optimal" or val2 < Fraction(1, 2):
            st1, val1, mu1, qks = check_hdlottery_minus_v(adj, n, v, cap_v_half=False)
            if shown < 3:
                print(f"\n1-OKP fail_with_cap example (n={n}, v={v}): adj={adj}")
                print(f"  val_cap={val2}, val_nocap={val1}")
                for q, w in zip(qks, mu1):
                    if w > 0:
                        print(f"    QK {q}: weight {w}")
                shown += 1
