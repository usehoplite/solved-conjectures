import random
from itertools import combinations
from fractions import Fraction
from test_t3_k2k1 import solve_jss_exact, reach2, get_kings_and_U, is_alpha_le_2, is_source_free, all_qks

# Part A: Check if ANY remaining-subcase K2+K1 digraph has t* = 1/2 and inspect its dual!
# Also test if an ABSTRACT K2+K1 with Q* (and z1 in U(0) cap U(1) constraints) can EVER have t* < 1/2!
print("=== PART A: Checking K2+K1 remaining subcase with Q* ===")
rng = random.Random(42)
tight_cases = 0
tested_k2k1 = 0
for trial in range(30000):
    n = rng.randint(5, 8)
    out = {u: set() for u in range(n)}
    out[1].add(2)
    if rng.random() < 0.25: out[2].add(1)
    for u in range(n):
        for v in range(n):
            if u == v or {u, v} in ({0, 1}, {0, 2}, {1, 2}): continue
            if rng.random() < 0.55: out[u].add(v)
    out[0].discard(3); out[1].discard(3); out[2].discard(3)
    for x in [x for x in range(n) if 3 in out[x]]:
        out[0].discard(x); out[1].discard(x)
    if not is_source_free(n, out) or not is_alpha_le_2(n, out): continue
    K, B, U = get_kings_and_U(n, out)
    if B != {0, 1, 2}: continue
    u01, u02 = U[0] & U[1], U[0] & U[2]
    if not u01 or not u02: continue
    if any((0 not in out[z] and z not in out[0]) for z in (u02 & K)): continue
    tested_k2k1 += 1
    # Check if Strong P holds on this K2+K1 digraph!
    qks = all_qks(n, out)
    has_sp = any(not (qks[i][0] & qks[j][0]) and len(qks[i][1] | qks[j][1]) == n
                 for i in range(len(qks)) for j in range(i+1, len(qks)))
    if not has_sp:
        tight_cases += 1
        t_val, _ = solve_jss_exact(n, qks)
        print(f"  No-StrongP remaining K2+K1: n={n}, t*={t_val}, U01={sorted(u01)}, U02={sorted(u02)}")
    if tested_k2k1 >= 80: break
print(f"Tested {tested_k2k1} remaining-subcase K2+K1 digraphs: {tight_cases} lacked Strong P.")

# Part B: Test our Delta^- <= 2 Partial-Drop Lift + Pair-5050 on random 2-in-regular SC digraphs!
print("\n=== PART B: Checking Delta^- <= 2 Partial-Drop Lift & Gen-5050 ===")
def is_sc(n, out):
    for s in range(n):
        vis = {s}; q = [s]
        while q:
            u = q.pop()
            for w in out[u]:
                if w not in vis: vis.add(w); q.append(w)
        if len(vis) != n: return False
    return True

def check_partial_drop_5050(n, out):
    # Check if there exist two disjoint vertices a1, a2 (or small indep sets A1, A2)
    # such that D - N^+[a1] is SF, |N^-(a1) \ N^+[a1]| <= 1, and same for a2, and a1 in N^+[a2], a2 in N^+[a1]
    # Wait: even more generally, check if ANY vertex a has D - N^+[a] source-free!
    sf_del_verts = []
    for a in range(n):
        rem = set(range(n)) - ({a} | out[a])
        if not rem:
            sf_del_verts.append((a, 0))
            continue
        if all(any(v in out[u] for u in rem) for v in rem):
            in_rem = sum(1 for u in rem if a in out[u])
            sf_del_verts.append((a, in_rem))
    return sf_del_verts

for n in [5, 6, 7, 8]:
    sc_cnt = 0
    has_any_sf_del = 0
    has_d_le_1_sf_del = 0
    for trial in range(500):
        out = {u: set() for u in range(n)}
        for v in range(n):
            u1 = rng.randrange(n)
            while u1 == v: u1 = rng.randrange(n)
            u2 = rng.randrange(n)
            while u2 == v or u2 == u1: u2 = rng.randrange(n)
            out[u1].add(v); out[u2].add(v)
        if not is_sc(n, out): continue
        sc_cnt += 1
        res = check_partial_drop_5050(n, out)
        if res: has_any_sf_del += 1
        if any(c <= 1 for _, c in res): has_d_le_1_sf_del += 1
    print(f"n={n}: SC={sc_cnt}, has_sf_del={has_any_sf_del}/{sc_cnt}, has_in_rem<=1={has_d_le_1_sf_del}/{sc_cnt}")
