import random
from fractions import Fraction
from probe_scc_and_singleqk import exact_joint_strong_sim_lp, get_b_relaxed_qks

def sources_mask(n, out_mask):
    has_in = 0
    for u in range(n):
        has_in |= out_mask[u]
    return ((1 << n) - 1) ^ has_in

# 1. Exhaustive over ALL DAGs on n=1..5 with B = Sources(H)!
print("Checking all DAGs on n=1..4 with B = Sources(H)...")
for n in range(1, 5):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    fails = 0
    total = 1 << len(pairs)
    for mask in range(total):
        out = [0] * n
        for idx, (u, v) in enumerate(pairs):
            if (mask >> idx) & 1:
                out[u] |= 1 << v
        B = sources_mask(n, out)
        qks, co = get_b_relaxed_qks(n, out, B)
        t_val, p, dual = exact_joint_strong_sim_lp(n, qks, co)
        if t_val < 0:
            fails += 1
            if fails == 1:
                print(f"  DAG CE at n={n}: out={out}, B={bin(B)}, t={t_val}, dual={dual}")
    print(f"  n={n}: {fails}/{total} failures")

# 2. Random DAGs and general digraphs on n=5..8 with B = Sources(H)
rng = random.Random(123)
for kind in ["DAG", "general"]:
    fails = 0
    total = 0
    for n in [5, 6, 7]:
        for trial in range(400):
            out = [0] * n
            p_arc = rng.choice([0.15, 0.25, 0.4, 0.6])
            for u in range(n):
                for v in range(n):
                    if u == v:
                        continue
                    if kind == "DAG" and u > v:
                        continue
                    if rng.random() < p_arc:
                        out[u] |= 1 << v
            B = sources_mask(n, out)
            qks, co = get_b_relaxed_qks(n, out, B)
            t_val, p, dual = exact_joint_strong_sim_lp(n, qks, co)
            total += 1
            if t_val < 0:
                fails += 1
                if fails == 1:
                    print(f"  {kind} CE at n={n}: out={[bin(x) for x in out]}, B={bin(B)}, t={t_val}")
                    print(f"    dual a={dual[0]}, b={dual[1]}")
    print(f"Random {kind} (n=5..7) with B=Sources(H): {fails}/{total} failures")
