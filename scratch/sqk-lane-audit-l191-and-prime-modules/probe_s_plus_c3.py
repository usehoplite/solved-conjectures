import random
from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t
from probe_relaxed_hd import is_sc

# H = {s} disjoint union C3 (4 vertices: 0=s, 1->2->3->1)
H_sC3 = [set(), {2}, {3}, {1}]

def check_s_plus_c3(nS, adjS, v):
    # Fast necessary condition check:
    qksS = find_qks(nS, adjS)
    if not qksS:
        return None
    in_v = {u for u in range(nS) if v in adjS[u]}
    used = set()
    for Q, _ in qksS:
        used |= Q
    if in_v & used:
        return None
    # Check if any QK Q_S containing v has Q_S \ {v} 2-reaching v:
    in2_v = set()
    for w in in_v:
        for u in range(nS):
            if w in adjS[u]:
                in2_v.add(u)
    for Q, _ in qksS:
        if v in Q:
            if (Q - {v}) & (in_v | in2_v):
                return None
    return qksS

# Test explicit subdivision of D4:
# D4: 0->1->2->0, 0->3->1. Subdivide 3->1 to 3->4->1:
# 0->1->2->0, 0->3->4->1, plus 0->4?
for name, nS, adjS, v in [
    ("D4_sub1", 5, [{1, 3}, {2}, {0}, {4}, {1}], 2),
    ("D4_sub2", 5, [{1, 3, 4}, {2}, {0}, {4}, {1}], 2),
    ("D4_sub3", 5, [{1, 3}, {2}, {0}, {4}, {1, 0}], 2),
]:
    N, adj = substitute(nS, adjS, v, 4, H_sC3)
    qks = find_qks(N, adj)
    t_jss, _ = solve_lp_max_t(N, qks, "jss")
    print(f"{name} (nS={nS}, SC={is_sc(nS, adjS)}, N={N}, #QKs={len(qks)}): jss={t_jss}")

# Random search for S (n=4..7, oriented, SC and non-SC) passing check_s_plus_c3!
rng = random.Random(2026)
found = 0
for trial in range(20000):
    nS = rng.choice([4, 5, 6, 7])
    adjS = [set() for _ in range(nS)]
    p = rng.uniform(0.25, 0.6)
    for i in range(nS):
        for j in range(i + 1, nS):
            if rng.random() < p:
                if rng.random() < 0.5:
                    adjS[i].add(j)
                else:
                    adjS[j].add(i)
    in_deg = [0] * nS
    for u in range(nS):
        for v in adjS[u]:
            in_deg[v] += 1
    if any(d == 0 for d in in_deg):
        continue
    for v in range(nS):
        qksS = check_s_plus_c3(nS, adjS, v)
        if qksS is not None:
            sc = is_sc(nS, adjS)
            N, adj = substitute(nS, adjS, v, 4, H_sC3)
            qks = find_qks(N, adj)
            t_jss, _ = solve_lp_max_t(N, qks, "jss")
            print(f"HIT! trial={trial}, nS={nS}, SC={sc}, v={v}, adjS={[sorted(s) for s in adjS]}")
            print(f"  S[v <- s+C3] (N={N}, #QKs={len(qks)}): jss = {t_jss}")
            if t_jss < Fraction(1, 2):
                for mode in ["jss_sym", "joint_sim", "strong_sim", "plain_sim"]:
                    tm, _ = solve_lp_max_t(N, qks, mode)
                    print(f"    {mode:10s}: t* = {tm}")
                found += 1
                if found >= 3 and sc:
                    break
    if found >= 3 and sc:
        break
print(f"Done. Found {found} counterexamples.")
