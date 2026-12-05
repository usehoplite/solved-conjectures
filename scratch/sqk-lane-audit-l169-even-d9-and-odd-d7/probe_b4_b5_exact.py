from itertools import combinations

def powerset(s, nonempty=True):
    s = list(s)
    start = 1 if nonempty else 0
    return [frozenset(c) for k in range(start, len(s)+1) for c in combinations(s, k)]

def max_antichain_info(elems, max_u=None):
    n = len(elems)
    comp = [[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and ((elems[i][0] >= elems[j][0] and elems[i][1] <= elems[j][1]) or
                           (elems[j][0] >= elems[i][0] and elems[j][1] <= elems[i][1])):
                comp[i][j] = True
    best = 0
    best_sets = []
    def bt(idx, cur, u_cnt):
        nonlocal best, best_sets
        if len(cur) + (n - idx) < best:
            return
        if idx == n:
            if len(cur) > best:
                best = len(cur)
                best_sets = [list(cur)]
            elif len(cur) == best and len(best_sets) < 5:
                best_sets.append(list(cur))
            return
        nu = u_cnt + (1 if "u" in elems[idx][1] else 0)
        if max_u is None or nu <= max_u:
            ok = True
            for c in cur:
                if comp[c][idx]:
                    ok = False
                    break
            if ok:
                cur.append(idx)
                bt(idx+1, cur, nu)
                cur.pop()
        bt(idx+1, cur, u_cnt)
    bt(0, [], 0)
    return best, best_sets

print("=== B4 (d=2, r=1, B != {u}) with max_u = 0,1,2,3,4 ===")
W2 = ["w1", "w2"]
elems_b4 = []
for A in powerset(W2, True):
    avail = set(W2 + ["u", "r"]) - set(A)
    for B in powerset(avail, True):
        if B == frozenset(["u"]): continue
        elems_b4.append((A, B))
for mu in [0, 1, 2, 3, 4]:
    b, ss = max_antichain_info(elems_b4, max_u=mu)
    print(f"B4 (|P|={len(elems_b4)}) max_u<={mu}: max_AC={b}")
    if ss:
        print("   ex:", [(sorted(elems_b4[i][0]), sorted(elems_b4[i][1])) for i in ss[0]])

print("\n=== B4 for S_rem ONLY (size 5) where Q1={q} is ALSO in S_u and r in B(q)! ===")
# Wait: in B4, ALL 6 elements of S_u must form an antichain of size 6 in elems_b4,
# AND at least 1 element q in S_u must have r in B(q)!
# Wait: what if we ALSO forbid B <= {w1, w2} for ALL s in S_u? No, Clean-Dom only forbids B >= {w1, w2}!
# What if we check B4 with |B| >= 2 and max_u <= 1,2,3?
elems_b4_b2 = [(A, B) for (A, B) in elems_b4 if len(B) >= 2]
for mu in [0, 1, 2, 3, 4]:
    b, ss = max_antichain_info(elems_b4_b2, max_u=mu)
    print(f"B4 (|B|>=2, |P|={len(elems_b4_b2)}) max_u<={mu}: max_AC={b}")

print("\n=== B5 (V0, d=3, B != {u}) with |B|>=2 and max_u=0,1,2 ===")
W3 = ["w1", "w2", "w3"]
elems_b5 = []
for A in powerset(W3, True):
    avail = set(W3 + ["u"]) - set(A)
    for B in powerset(avail, True):
        if B == frozenset(["u"]): continue
        elems_b5.append((A, B))
elems_b5_b2 = [(A, B) for (A, B) in elems_b5 if len(B) >= 2]
for mu in [0, 1, 2, 3]:
    b, ss = max_antichain_info(elems_b5_b2, max_u=mu)
    print(f"B5 (|B|>=2, |P|={len(elems_b5_b2)}) max_u<={mu}: max_AC={b}")
    if ss:
        print("   ex:", [(sorted(elems_b5_b2[i][0]), sorted(elems_b5_b2[i][1])) for i in ss[0]])

print("\n=== CHECK: What if B5 has NO arc between w_i and w_j? No, check what gives 10 and 14! ===")
# WAIT A SECOND! Look at B2: d=1 -> 1, d=2 -> 3!
# Where does 3 come from for d=2?!
# In d=2, V0: total pairs (A, B) with A <= {w1,w2}, B <= {u, w1, w2} \ A is 7.
# What if B is restricted to NOT have... wait:
# If A = {w1, w2}: B = {u} (1)
# If A = {w1}: B in {{u}, {w2}, {u, w2}} (3)
# If A = {w2}: B in {{u}, {w1}, {u, w1}} (3)
# Wait: why did Lane 169 say 10-elem for B4 and 14-elem for B5?!
# CHECK: For d=2, r=1, if A is a subset of {w1,w2} (3 choices), and B is a subset of {u, r} (3 choices, 2 without {u}): 3*2=6.
# What if ONLY 1 element of {w1,w2} can be in B? Still 14 for B4!
# WAIT: What if in B4, s in S_rem CANNOT have r in B?!
# No, we checked no_r: |P|=4!
# WAIT: What if in B4, B is a subset of {u, w1, w2, r} \ A AND B != {u} AND B != {w1} AND B != {w2} AND B != {r}? That's |B|>=2 -> |P|=9!
# WAIT: What if in B4, B != {u} AND (s in S_rem => r not in B OR ...)?
# Let's check B5: |P| = 31 (all), 24 (no {u}), 15 (|B|>=2).
# WAIT A SECOND!! 15 - 1 = 14!! What is 15 - 1?!
# In B5 (d=3, V0):
# |A|=1 (3): B <= {u, wj, wk} -> |B|>=2 gives 4 each = 12
# |A|=2 (3): B = {u, wk} -> 1 each = 3
# Total = 15!
# What about B <= {u, w1, w2, w3} \ A with u in B? 1 + 3*2 + 3*4 = 19. Minus B={u} (7) = 12.
# WAIT: What if D is transitive-out-arc-free? No!
# Wait: check what gives (1, 3) for B2, 10 for B4, 14 for B5!
print("Checking subset counts:")
# What if in B2/B4/B5, for s in S_u, we ALSO require N^+(s) != {w_i} when ... no.
# Wait: what if we check B_tilde = B \cap {u, w_1..w_d} vs B_tilde = ...
# Wait: in B2, for d=2: ({w1},{w2}), ({w2},{w1}), ({w1,w2},{u}) has size 3!
# Wait: why did our probe_posets.py give max_AC = 4 for V0 d=2 cd=0 no_u=0?!
# Because ({w1},{u}), ({w1},{w2}), ({w2},{u}), ({w2},{w1}) has size 4!
# Wait: if you DO NOT allow w_i -> w_j... no, s -> w_j is NOT w_i -> w_j!
