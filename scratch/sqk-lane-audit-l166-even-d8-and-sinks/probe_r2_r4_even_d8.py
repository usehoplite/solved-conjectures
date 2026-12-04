def max_antichain(in_pool, out_pool):
    """
    Exact maximum antichain of pairs (A, B) with:
      empty != A <= in_pool, empty != B <= out_pool, A cap B = empty,
      under (A2, B2) <= (A1, B1) iff A2 <= A1 and B2 >= B1.
    """
    elems = []
    for am in range(1, 1 << len(in_pool)):
        A = frozenset(in_pool[i] for i in range(len(in_pool)) if (am >> i) & 1)
        for bm in range(1, 1 << len(out_pool)):
            B = frozenset(out_pool[i] for i in range(len(out_pool)) if (bm >> i) & 1)
            if A.isdisjoint(B):
                elems.append((A, B))
    n = len(elems)
    adj = [[] for _ in range(n)]
    for i in range(n):
        Ai, Bi = elems[i]
        for j in range(n):
            if i != j and Ai <= elems[j][0] and elems[j][1] <= Bi:
                adj[i].append(j)
    match_r = [-1] * n
    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False
    m = 0
    for i in range(n):
        vis = [False] * n
        if dfs(i, vis):
            m += 1
    return n, n - m, elems

# R4: d^+(u) = 2, N^+(u) = {w1, w2}, |R1| = 1 (R1 = {r1}), w1 not in N^+(S_rem) by Clean-Dom
# Every s in S_rem has A = N^-(s) <= {w1, w2}, B = N^+(s) <= {u, w2, r1}, A cap B = empty.
n_p, ac_r4, elems_r4 = max_antichain(['w1', 'w2'], ['u', 'w2', 'r1'])
print(f"R4 (d^+=2, |R1|=1, w1 avoided): poset={n_p}, max_antichain={ac_r4}, needed |S_rem|>=5 -> {'IMPOSSIBLE!' if ac_r4 < 5 else 'possible'}")

# WAIT: what if u is NOT in N^+(s) for s in S_rem? (Check with u excluded too, e.g. if Hit-Cap / no s->u)
n_p2, ac_r4_nou, _ = max_antichain(['w1', 'w2'], ['w2', 'r1'])
print(f"R4 (no s->u): poset={n_p2}, max_antichain={ac_r4_nou}")

# WAIT: for R4 with |R1|=1, Q1 = {q1}, R1 = {r1}, q1 -> r1!
# Remember: q1 in S_u ALSO has N^-(q1) <= {w1, w2}!
# Could q1 be in the same poset? Wait: q1 -> r1, and q1 might also point to u or w1 or w2 or outside!
# What about Q0-Domination Exclusion? N^+(u) = {w1, w2} not <= N^+(Q0)!
# What about S_rem hitting u? If ANY s in S_rem has s -> u, does that give anything?
# Wait: let's list ALL antichains of size >= 5 in R4!
def count_max_antichains(elems, target_k):
    n = len(elems)
    comp = [0] * n
    for i in range(n):
        Ai, Bi = elems[i]
        for j in range(n):
            if i != j:
                Aj, Bj = elems[j]
                if (Ai <= Aj and Bj <= Bi) or (Aj <= Ai and Bi <= Bj):
                    comp[i] |= (1 << j)
    found = []
    def bt(idx, chosen, avail_mask):
        if len(chosen) + avail_mask.bit_count() < target_k:
            return
        if len(chosen) >= target_k:
            found.append([elems[i] for i in chosen])
        while avail_mask:
            lsb = avail_mask & -avail_mask
            i = lsb.bit_length() - 1
            avail_mask ^= lsb
            bt(i + 1, chosen + [i], avail_mask & ~comp[i])
    bt(0, [], (1 << n) - 1)
    return found

acs_r4 = count_max_antichains(elems_r4, 5)
print(f"R4 antichains of size >= 5: {len(acs_r4)} (max size = {max((len(x) for x in acs_r4), default=0)})")
for ac in acs_r4[:10]:
    print(" ", [(sorted(a), sorted(b)) for a, b in ac])

# Also check R2: d^+(u) = 3, N^+(u) = {w1, w2, w3}, V_0 (R1 = empty), w1 avoided by Clean-Dom
n_p_r2, ac_r2, elems_r2 = max_antichain(['w1', 'w2', 'w3'], ['u', 'w2', 'w3'])
print(f"\nR2 (d^+=3, V_0, w1 avoided): poset={n_p_r2}, max_antichain={ac_r2}, needed |S_u|>=6")
acs_r2 = count_max_antichains(elems_r2, 6)
print(f"R2 antichains of size >= 6: {len(acs_r2)}")
# For each R2 antichain of size >= 6, check minimum number of elements pointing to w2 or w3,
# and check if ANY element in S_u has d_in=1, d_out=1 (which has Delta_beta >= 2!)
min_d11 = 999
min_to_w23 = 999
for ac in acs_r2:
    # count elements with |A|==1 and |B|==1 (these are W1 vertices with d^+=1! Wait: on even n, d^+=1 => |S_s|>=7, Delta_beta>=2!)
    # WAIT A SECOND! If s in S_u has B = {x} (so d^+(s)=1!), then s has d^+(s)=1, so |S_s|>=7!
    # Even better: if B = {u}, then d^+(s) = 1 and N^+(s) = {u}!!
    # WHOA!! CHECK THAT!!
    # If s in S_u has N^+(s) = {u} (so d^+(s) = 1), what is S_s?!
    # S_s is the set of W1-children of u!!
    # Since d^-(u) = 1 (u in R2 or R4!), wait: |S_s| = ell(u) <= d^+(u)!!
    # FOR R4: d^+(u) = 2 => ell(u) <= 2 < 7!! IMPOSSIBLE!!
    # FOR R2: d^+(u) = 3 => ell(u) <= 3 < 7!! IMPOSSIBLE!!
    pass
print("\nHOLD ON!! CHECK s -> u WITH d^+(s) = 1!!")
print("If s has N^+(s) = {u}, then d^+(s) = 1, so |S_s| = ell(u) <= d^+(u)!")
print("By our Even-n d^+=1 Lemma, |S_s| >= 7, so d^+(u) >= 7!!")
print("Therefore for BOTH R4 (d^+=2) AND R2 (d^+=3), NO vertex s can have N^+(s) = {u}!!")

# Re-run R4 and R2 EXCLUDING B == {'u'}!!
def max_antichain_no_bu(in_pool, out_pool):
    elems = []
    for am in range(1, 1 << len(in_pool)):
        A = frozenset(in_pool[i] for i in range(len(in_pool)) if (am >> i) & 1)
        for bm in range(1, 1 << len(out_pool)):
            B = frozenset(out_pool[i] for i in range(len(out_pool)) if (bm >> i) & 1)
            if A.isdisjoint(B) and B != frozenset(['u']):
                elems.append((A, B))
    n = len(elems)
    adj = [[] for _ in range(n)]
    for i in range(n):
        Ai, Bi = elems[i]
        for j in range(n):
            if i != j and Ai <= elems[j][0] and elems[j][1] <= Bi:
                adj[i].append(j)
    match_r = [-1] * n
    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False
    m = 0
    for i in range(n):
        vis = [False] * n
        if dfs(i, vis):
            m += 1
    return n, n - m, elems

n_p4, ac4, _ = max_antichain_no_bu(['w1', 'w2'], ['u', 'w2', 'r1'])
print(f"R4 (excluding B={{u}}): poset={n_p4}, max_antichain={ac4}, needed |S_rem|>=5 -> {'IMPOSSIBLE!' if ac4 < 5 else 'possible'}")
n_p2, ac2, elems2_nobu = max_antichain_no_bu(['w1', 'w2', 'w3'], ['u', 'w2', 'w3'])
print(f"R2 (excluding B={{u}}): poset={n_p2}, max_antichain={ac2}, needed |S_u|>=6 -> {'IMPOSSIBLE!' if ac2 < 6 else 'possible'}")
