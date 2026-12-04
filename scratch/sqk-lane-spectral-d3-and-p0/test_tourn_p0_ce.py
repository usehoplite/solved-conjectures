#!/usr/bin/env python3
"""
Construct a TOURNAMENT (zero digons!) refuting P0, R0, and P0_maxcovH!
Base: C = Paley tournament P_7 (vertices 0..6, i -> i+1, i+2, i+4 mod 7), weight 1 each (W=7).
For each v in 0..6:
  N^-_C(v) = {v+3, v+5, v+6} mod 7, which is a C_3: (v+3)->(v+5)->(v+6)->(v+3)?
  Check: 5-3=2 (arc!), 6-5=1 (arc!), 3-6=4 (arc!). YES!
  Wait: Notice that the 3-subsets {v, a, b} for a->b in N^-_C(v) are:
    {v, v+3, v+5} = {v, v+3, v+5} -> differences from v+3: {0, 2, 4} -> WAIT:
      (v+3)->(v+5) (diff 2), (v+5)->v (diff 2), (v+3)->v (diff 4)! It's a transitive triple!
    {v, v+5, v+6} -> diffs: (v+5)->(v+6) (1), (v+6)->v (1), (v+5)->v (2)! Transitive triple!
    {v, v+6, v+3} -> diffs: (v+6)->(v+3) (4), (v+3)->v (4), (v+6)->v (1)! Transitive triple!
  In fact, notice EVERY vertex y that beats ONLY 3 vertices of C has w(N^+_D[y]) = 3/7 < 1/2!!
  We just need to orient Y (the 21 zero-weight vertices y_{v, 0}, y_{v, 1}, y_{v, 2}) so that:
  for every v in 0..6, NO vertex in N^-_C(v) = {v+3, v+5, v+6} is a king of H_v!
  Wait: for a = v+3 in H_v, a must NOT reach y_{v, 0} in 2 steps inside H_v!
  Which vertices z in H_v have a -> z?
  - In C cap H_v: ONLY b = v+5 (and y_{v,0} -> b, so a -> b does NOT reach y_{v,0}!).
  - In Y cap H_v: any y_{u, r} that beats v (so y_{u, r} in H_v) AND loses to a (so a -> y_{u, r})!
    To prevent a -> y_{u, r} -> y_{v, 0}, we simply need:
      y_{v, 0} -> y_{u, r} whenever v in S(y_{u,r}) and a not in S(y_{u,r})!
  Let's check if that orientation constraint on Y is acyclic (or solvable by SAT / greedy)!
"""
from fractions import Fraction

# Paley P_7: QR = {1, 2, 4}
QR = {1, 2, 4}
def p7_arc(i, j):
    return ((j - i) % 7) in QR

# For each v in 0..6, N^-_C(v) = [v+3, v+5, v+6] mod 7 (in C_3 order: m0->m1->m2->m0)
# Create 21 zero-weight vertices: idx = 7 + 3*v + r (r=0,1,2)
# y_{v,0} beats {v, m0, m1} (blocks m0)
# y_{v,1} beats {v, m1, m2} (blocks m1)
# y_{v,2} beats {v, m2, m0} (blocks m2)
S_sets = []
for v in range(7):
    ms = [(v + 3) % 7, (v + 5) % 7, (v + 6) % 7]
    for r in range(3):
        S_sets.append({v, ms[r], ms[(r + 1) % 3]})

# Check constraints between y_i and y_j (0 <= i, j < 21):
# y_i = y_{v, r} blocks a = ms[r] in H_v.
# For any y_j (j != i): if v in S_sets[j] (so y_j in H_v) and a not in S_sets[j] (so a -> y_j):
#   we REQUIRE y_i -> y_j!
req = [set() for _ in range(21)]
conflicts = 0
for i in range(21):
    v = i // 3
    r = i % 3
    ms = [(v + 3) % 7, (v + 5) % 7, (v + 6) % 7]
    a = ms[r]
    for j in range(21):
        if i == j: continue
        if (v in S_sets[j]) and (a not in S_sets[j]):
            req[i].add(j)

for i in range(21):
    for j in req[i]:
        if i in req[j]:
            conflicts += 1
print(f"21-vertex Y (with P_7): mutual conflicts = {conflicts // 2}")

# Wait: what if conflicts > 0? We can check why: i=(v,r) and j=(u,s) conflict iff
# v in S(j), a_i not in S(j), AND u in S(i), a_j not in S(i).
# Even simpler: what if we ONLY need to block a in H_v by putting y_{v, r} AFTER all other y's,
# OR use a slightly larger Paley tournament, OR check if the 21 vertices have 0 conflicts!
if conflicts == 0:
    n = 28
    out = [set() for _ in range(n)]
    # C = 0..6
    for i in range(7):
        for j in range(7):
            if i != j and p7_arc(i, j):
                out[i].add(j)
    # C vs Y
    for idx in range(21):
        y = 7 + idx
        for c in range(7):
            if c in S_sets[idx]: out[y].add(c)
            else: out[c].add(y)
    # Y vs Y
    for i in range(21):
        for j in range(i + 1, 21):
            if j in req[i]: out[7 + i].add(7 + j)
            elif i in req[j]: out[7 + j].add(7 + i)
            else: out[7 + i].add(7 + j)
    # Verify tournament
    for i in range(n):
        for j in range(i + 1, n):
            assert (j in out[i]) ^ (i in out[j])
    w = [1] * 7 + [0] * 21
    W = 7
    # Compute best_lift(v) for v in 0..6
    best_lifts = []
    for v in range(n):
        H = [u for u in range(n) if u != v and u not in out[v]]
        Hset = set(H)
        WH = sum(w[u] for u in H)
        bl = Fraction(0)
        for q in H:
            oq = out[q] & Hset
            r2 = {q} | oq
            for z in oq: r2 |= (out[z] & Hset)
            if r2 == Hset:
                cH = w[q] + sum(w[u] for u in oq)
                if 2 * cH >= WH:
                    cD = Fraction(w[q] + sum(w[u] for u in out[q]), W)
                    if cD > bl: bl = cD
        best_lifts.append(bl)
    p0 = sum(Fraction(w[v], W) * best_lifts[v] for v in range(n))
    r0 = max(best_lifts[v] for v in range(7))
    ex = max(best_lifts)
    print(f"T28 (TOURNAMENT, ZERO DIGONS!): P0 = {p0}, R0 = {r0}, Exist-CL = {ex}")
    print(f"  best_lifts on C (0..6): {[str(best_lifts[v]) for v in range(7)]}")
else:
    print("Inspecting conflicts...")
    for i in range(21):
        for j in req[i]:
            if i in req[j] and i < j:
                print(f"  conflict: i=({i//3},{i%3}) S={sorted(S_sets[i])} vs j=({j//3},{j%3}) S={sorted(S_sets[j])}")
                break
