from itertools import combinations

def powerset(s, nonempty=True):
    s = list(s)
    start = 1 if nonempty else 0
    return [frozenset(c) for k in range(start, len(s)+1) for c in combinations(s, k)]

def all_antichains_ge(elems, min_size, max_u=None):
    n = len(elems)
    comp = [[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and ((elems[i][0] >= elems[j][0] and elems[i][1] <= elems[j][1]) or
                           (elems[j][0] >= elems[i][0] and elems[j][1] <= elems[i][1])):
                comp[i][j] = True
    res = []
    def bt(idx, cur, u_cnt):
        if len(cur) + (n - idx) < min_size:
            return
        if idx == n:
            if len(cur) >= min_size:
                res.append(list(cur))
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
    return res

W3 = ["w1", "w2", "w3"]
elems_b5 = []
for A in powerset(W3, True):
    avail = set(W3 + ["u"]) - set(A)
    for B in powerset(avail, True):
        if B == frozenset(["u"]): continue
        elems_b5.append((A, B))

acs6 = all_antichains_ge(elems_b5, 6, max_u=1)
print(f"B5 (|P|={len(elems_b5)}, max_u<=1): total antichains of size >= 6: {len(acs6)}")

# For each AC, check for each w in W3 whether w has two in-neighbors in S_u with disjoint A(s),
# which forces alpha(w) = 0!
all_alpha0_count = 0
min_alpha0_w = 3
for ac in acs6:
    a0_ws = []
    for w in W3:
        in_As = [elems_b5[i][0] for i in ac if w in elems_b5[i][1]]
        # Check if intersection of all in_As is empty
        if len(in_As) >= 2:
            inter = set(W3)
            for a in in_As:
                inter &= set(a)
            if len(inter) == 0:
                a0_ws.append(w)
    min_alpha0_w = min(min_alpha0_w, len(a0_ws))
    if len(a0_ws) == 3:
        all_alpha0_count += 1
    else:
        print("  Exception AC (len=%d, a0_ws=%s):" % (len(ac), a0_ws),
              [(sorted(elems_b5[i][0]), sorted(elems_b5[i][1])) for i in ac])
print(f"All 3 w_i forced to alpha(w_i)=0 in {all_alpha0_count}/{len(acs6)} antichains (min_alpha0_w={min_alpha0_w})")

# Also check: in EVERY AC of size >= 6 (max_u <= 1), how many W1-in-neighbors does each w_i get,
# and what is the minimum number of non-sending in-neighbors of each w_i?
for ac in acs6[:10]:
    # Print summary
    lens = [len(elems_b5[i][1]) for i in ac]
    pass

# Also check max_u <= 2, 3 for V0 d=3!
for mu in [0, 1, 2, 3]:
    acs = all_antichains_ge(elems_b5, 6, max_u=mu)
    a0_min = 3
    for ac in acs:
        a0 = 0
        for w in W3:
            in_As = [elems_b5[i][0] for i in ac if w in elems_b5[i][1]]
            if len(in_As) >= 2:
                inter = set(W3)
                for a in in_As: inter &= set(a)
                if not inter: a0 += 1
        a0_min = min(a0_min, a0)
    print(f"V0 d=3 max_u<={mu}: #ACs(>=6)={len(acs)}, min #w_i with forced alpha(w_i)=0 is {a0_min}")
