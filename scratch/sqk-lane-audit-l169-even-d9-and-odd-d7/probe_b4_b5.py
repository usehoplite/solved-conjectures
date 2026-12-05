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
    # Branch and bound for max independent set in comparability graph (with optional max_u constraint)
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
            elif len(cur) == best:
                if len(best_sets) < 10:
                    best_sets.append(list(cur))
            return
        # Try including idx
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

print("=== B5: V0, d=3, NO CleanDom, no_u=1 (B != {u}) ===")
W = ["w1", "w2", "w3"]
elems_b5 = []
for A in powerset(W, True):
    avail = set(W + ["u"]) - set(A)
    for B in powerset(avail, True):
        if B == frozenset(["u"]): continue
        elems_b5.append((A, B))
best, sets = max_antichain_info(elems_b5, max_u=1)
print(f"Full B5 (|P|={len(elems_b5)}) with max_u<=1 (since d^-(u)=1): max_AC={best}, #examples={len(sets)}")
for s in sets[:3]:
    print("  AC:", [(sorted(elems_b5[i][0]), sorted(elems_b5[i][1])) for i in s])

best0, sets0 = max_antichain_info(elems_b5, max_u=0)
print(f"Full B5 with max_u==0: max_AC={best0}, #examples={len(sets0)}")
for s in sets0[:3]:
    print("  AC:", [(sorted(elems_b5[i][0]), sorted(elems_b5[i][1])) for i in s])

print("\n=== B4: d=2, r=1, NO CleanDom, no_u=1 ===")
W2 = ["w1", "w2"]
elems_b4 = []
for A in powerset(W2, True):
    avail = set(W2 + ["u", "r"]) - set(A)
    for B in powerset(avail, True):
        if B == frozenset(["u"]): continue
        elems_b4.append((A, B))
best4, sets4 = max_antichain_info(elems_b4)
print(f"Full B4 (|P|={len(elems_b4)}): max_AC={best4}, #examples={len(sets4)}")
for s in sets4[:5]:
    r_cnt = sum(1 for i in s if "r" in elems_b4[i][1])
    print("  AC (r_cnt=%d):" % r_cnt, [(sorted(elems_b4[i][0]), sorted(elems_b4[i][1])) for i in s])

print("\n=== WAIT: What if in B4, s in S_rem CANNOT point to r (i.e. B <= {u,w1,w2}) vs CAN point to r? ===")
# Wait: if s in S_rem points to r, can we ALSO peel s FIRST instead of q?!
# YES!! If s in S_u points to r, then s is ALSO eligible to be peeled into Q_1!
# What if we check whether B4 has ANY antichain of size 6 where EVERY element with r in B has N+(q) <= {u,w1,w2,r}?
print("=== Check B4 with NO r in B (i.e. S_rem has no arc to r): ===")
elems_b4_nor = [(A, B) for (A, B) in elems_b4 if "r" not in B]
b, ss = max_antichain_info(elems_b4_nor)
print(f"B4 no_r (|P|={len(elems_b4_nor)}): max_AC={b}")

print("\n=== WAIT: What if in B4, B != {u} AND B != {w1} AND B != {w2}? (Only valid if d^+(w_i)<=6!) ===")
elems_b4_now = [(A, B) for (A, B) in elems_b4 if B not in (frozenset(["w1"]), frozenset(["w2"]))]
b, ss = max_antichain_info(elems_b4_now)
print(f"B4 no_w_singleton (|P|={len(elems_b4_now)}): max_AC={b}")

print("\n=== WAIT: What if in B4, A is restricted or B is restricted? Check size-10 and size-14 posets! ===")
# Wait: in B4, what if s in S_rem has A <= {w1,w2} (3), B <= {u,w1,w2,r} \ A, AND B != {u}, AND what if B is NOT allowed to be {w1} or {w2} or {r}?
elems_b4_nosingle = [(A, B) for (A, B) in elems_b4 if len(B) >= 2]
b, ss = max_antichain_info(elems_b4_nosingle)
print(f"B4 |B|>=2 (|P|={len(elems_b4_nosingle)}): max_AC={b}")
