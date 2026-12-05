import random
from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t

def is_sc(n, adj):
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) < n:
            return False
    return True

def check_gadget(name, nS, adjS, v_sub):
    C3_adj = [{1}, {2}, {0}]
    qksS = find_qks(nS, adjS)
    in_v = {u for u in range(nS) if v_sub in adjS[u]}
    # Check if any QK of S hits in_v
    hit_in = [Q for Q, _ in qksS if Q & in_v]
    has_v = [Q for Q, _ in qksS if v_sub in Q]
    print(f"=== {name} (nS={nS}, SC={is_sc(nS, adjS)}, v_sub={v_sub}) ===")
    print(f"  #QKs(S)={len(qksS)}, hit N-(v)={len(hit_in)}, contain v={len(has_v)}")
    for Q, _ in qksS:
        print("    S-QK:", sorted(Q))
    N, adj = substitute(nS, adjS, v_sub, 3, C3_adj)
    qks = find_qks(N, adj)
    t_jss, _ = solve_lp_max_t(N, qks, "jss")
    t_jsym, _ = solve_lp_max_t(N, qks, "jss_sym")
    t_jsim, _ = solve_lp_max_t(N, qks, "joint_sim")
    t_ssim, _ = solve_lp_max_t(N, qks, "strong_sim")
    t_psim, _ = solve_lp_max_t(N, qks, "plain_sim")
    print(f"  S[v<-C3] (N={N}, #QKs={len(qks)}): jss={t_jss}, jss_sym={t_jsym}, joint_sim={t_jsim}, strong_sim={t_ssim}, plain_sim={t_psim}")
    return t_jss

# Construction 1: Take T4 + (2 -> z) where z is a sink!
# T4: 0->1->2->0, 0->3->1, 2->3? Wait: let's make a tournament T4 on {0,1,2,3} where 2 is NOT a king or 2 has in-deg 1 from 1.
# In D4: 0->1->2->0, 0->3->1. Add 3->2? No.
# Try non-SC S5: D4 + vertex 4 (sink) with 3->4!
# Wait: if 3->4 (sink), then {2, 4} is a QK! To prevent {2, 4} from being a QK, make 4 NOT independent from 2? No, if 4->2 then 4 in N-(2).
# What if 3->4->5 where 5 is a sink? Then {2, 5} is a QK!
# Wait: why was {2, 4} a QK? Because 2->0->3 reaches 3!
# What if we make 3->4 and 4->5 and 5->... wait: in ANY digraph, if 4 is a sink, {2, 4} doesn't need 4 to reach anything!
# WAIT: to stop {2, y} from being a QK, y MUST NOT BE INDEPENDENT FROM 2? No, if y is independent from 2, {2, y} covers y!
# Unless {2, y} FAILS to 2-reach some OTHER vertex z!
# Let's test: add y1, y2 with 3 -> y1, 3 -> y2, and y1 -> y2 (so y1, y2 are adjacent, only {3} covers both, wait {2, y1} covers y2!).
# What if 3 -> y1 -> y2 -> y3 -> y1 (a C3!), and 3 -> {y1, y2, y3}? Then {2, y1} STILL 2-reaches y2, y3!
# What if 3 -> {a, b, c, d} where {a,b,c,d} is a K4 or something? No, in a tournament a king 2-reaches everything!
# What if 3 -> H where H has NO single vertex that 2-reaches H, e.g., H = C4 (4-cycle)?!
# YES!! In C4: 4->5->6->7->4, a single vertex only 2-reaches 3 of the 4 vertices, NOT the 4th!
# And if 3 -> {4, 5, 6, 7}, then {2, 3} 1-reaches ALL of C4, while {2, 4, 6} has size 3!
# Wait: {2, 4, 6} IS independent and IS a QK!
# Wait: how do we make 2 ONLY pair with 3?!
# What if we search random small digraphs S (n=5..8) for a vertex v such that:
#   in_v is hit rarely, and S[v <- C3] has jss < 1/2?!

# First test: S5 = D4 + sink z with 3 -> z, and 0 -> 3 -> 1 -> 2 -> 0, 0 -> 1.
# Wait: also test T4 + (2 -> z) where T4 = {0->1, 1->2, 2->0, 0->3, 3->1, 3->2}? No, in Lane 191, T4+(2->z):
# Let's test a bunch of random oriented SC and non-SC digraphs S of size 5, 6, 7!
rng = random.Random(42)
min_jss = Fraction(1)
best = None

def quick_bad_vertex_filter(nS, adjS):
    # Necessary condition for S[v <- C3] to fail JSS via the naive obstruction:
    # v has low Pr[v in N+(Q)] in S. Actually just check if there is a vertex v with N-(v) disjoint from ALL QKs of S!
    qksS = find_qks(nS, adjS)
    if not qksS:
        return []
    used = set()
    for Q, _ in qksS:
        used |= Q
    cands = []
    for v in range(nS):
        in_v = {u for u in range(nS) if v in adjS[u]}
        if in_v and not (in_v & used):
            cands.append(v)
    return cands

C3_adj = [{1}, {2}, {0}]
checked = 0
for trial in range(5000):
    nS = rng.choice([5, 6, 7])
    adjS = [set() for _ in range(nS)]
    p = rng.uniform(0.25, 0.55)
    for i in range(nS):
        for j in range(i + 1, nS):
            if rng.random() < p:
                if rng.random() < 0.5:
                    adjS[i].add(j)
                else:
                    adjS[j].add(i)
    # ensure source-free
    in_deg = [0] * nS
    for u in range(nS):
        for v in adjS[u]:
            in_deg[v] += 1
    if any(d == 0 for d in in_deg):
        continue
    cands = quick_bad_vertex_filter(nS, adjS)
    for v in cands:
        checked += 1
        N, adj = substitute(nS, adjS, v, 3, C3_adj)
        qks = find_qks(N, adj)
        if len(qks) > 60:
            continue
        t_jss, _ = solve_lp_max_t(N, qks, "jss")
        if t_jss < min_jss:
            min_jss = t_jss
            best = (nS, [set(s) for s in adjS], v, is_sc(nS, adjS), t_jss)
            print(f"New min jss = {t_jss} at trial {trial}, nS={nS}, SC={best[3]}, v={v}, adjS={[sorted(s) for s in adjS]}")
            if t_jss < Fraction(1, 2):
                break
    if min_jss < Fraction(1, 2):
        break

print(f"Done. Checked {checked} candidates. min_jss = {min_jss}")
if best and best[4] < Fraction(1, 2):
    check_gadget("FOUND CE!", best[0], best[1], best[2])
