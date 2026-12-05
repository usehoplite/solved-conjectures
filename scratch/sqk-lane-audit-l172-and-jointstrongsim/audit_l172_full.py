import itertools
from fractions import Fraction

# 1. Exact brute-force check of P_{!={u}}(3,0) size-6 antichains with max_u <= 1 vs == 0
def check_p30_bruteforce():
    W = [0, 1, 2]
    u = -1
    elems = []
    for a_mask in range(1, 8):
        A = frozenset(i for i in W if (a_mask >> i) & 1)
        avail = [u] + [i for i in W if i not in A]
        for b_mask in range(1, 1 << len(avail)):
            B = frozenset(avail[j] for j in range(len(avail)) if (b_mask >> j) & 1)
            if B == frozenset([u]):
                continue
            elems.append((A, B))
    assert len(elems) == 24
    # Precompute comparability matrix
    comp = [[False]*24 for _ in range(24)]
    for i in range(24):
        Ai, Bi = elems[i]
        for j in range(24):
            if i == j: continue
            Aj, Bj = elems[j]
            if (Ai <= Aj and Bj <= Bi) or (Aj <= Ai and Bi <= Bj):
                comp[i][j] = True
    has_u = [(-1 in elems[i][1]) for i in range(24)]
    cnt_u0 = 0
    cnt_u1 = 0
    cnt_all = 0
    for comb in itertools.combinations(range(24), 6):
        ok = True
        for a in range(6):
            ca = comp[comb[a]]
            for b in range(a+1, 6):
                if ca[comb[b]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt_all += 1
            uc = sum(has_u[i] for i in comb)
            if uc == 0: cnt_u0 += 1
            if uc <= 1: cnt_u1 += 1
    print(f"Brute-force P_!={{u}}(3,0): total size-6 ACs={cnt_all}, max_u<=1: {cnt_u1}, max_u==0: {cnt_u0}")

check_p30_bruteforce()

# 2. Exact check of all 11 (d, r) posets for d=1..4
def build_poset(d, r, forbid_u_only=True):
    W = list(range(d))
    R = list(range(d, d + r))
    u = -1
    elems = []
    for a_mask in range(1, 1 << d):
        A = frozenset(i for i in W if (a_mask >> i) & 1)
        avail = [u] + [i for i in W if i not in A] + R
        m = len(avail)
        for b_mask in range(1, 1 << m):
            B = frozenset(avail[j] for j in range(m) if (b_mask >> j) & 1)
            if forbid_u_only and B == frozenset([u]):
                continue
            elems.append((A, B))
    return elems

def max_antichain_dilworth(elems):
    """Exact max antichain via Dilworth's theorem = n - max matching in bipartite comparability graph!"""
    n = len(elems)
    adj = [[] for _ in range(n)]
    for i in range(n):
        Ai, Bi = elems[i]
        for j in range(n):
            if i == j: continue
            Aj, Bj = elems[j]
            if Ai <= Aj and Bj <= Bi: # strict i < j
                adj[i].append(j)
    # Kuhn's max bipartite matching
    match_r = [-1] * n
    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False
    matched = 0
    for u in range(n):
        if dfs(u, [False] * n):
            matched += 1
    return n - matched

print("\nExact Dilworth table for (d, r):")
pairs = [(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)]
for d, r in pairs:
    # For d=1, forbid_u_only is False (since we are proving B3!)
    forb = (d >= 2)
    elems = build_poset(d, r, forbid_u_only=forb)
    mac = max_antichain_dilworth(elems)
    req = d + r + 3
    print(f"  (d={d}, r={r}, forb_u={forb}): |P|={len(elems):3d}, max_AC={mac:3d}, req={req}, status={'IMPOSSIBLE' if mac < req else 'POSSIBLE'}")

# 3. Repaired Theorem B: Even-order oriented Delta^- <= 8 discharging
print("\n=== REPAIRED THEOREM B (Even-order oriented Delta^- <= 8, zero SF) ===")
# Initial charge: c0(v) = d^+(v) - d^-(v) - (1 if v in V0 else 2)? Wait:
# Let's check exact sum of c0(v) on even-order min-CE!
# Recall: sum_v (|S_v| - d^+(v))? No!
# sum_v |S_v| <= sum_v |{s: N^-(s) subset N^+[v]}|? No, wait:
# Each s in W_1 (d^-(s) = 1) has unique in-neighbor p(s); s in S_v iff v -> p(s) (and v not -> s).
# So s in W_1 is counted in S_v at most d^-(p(s)) times!
# Let's check the EXACT baseline charge formula from Lanes 158/164/166/169/172:
# For every v: |S_v| >= d^+(v) + 3 (if v in V0) or d^+(v) + 4 (if v in V1) [on even n!]
# Wait: each u in W_1 with d^-(u) = 1 contributes +1 to |S_v| for each v in N^-(p(u)) \ N^-(u),
# Wait: no! Each v in W_k contributes to |S_u|?
# Standard charge (from Lane 158/164/166/169/172):
#   c0(v) = (d^+(v) + 3 + (1 if V1 else 0)) - ... wait: let's check sum_v |S_v|!
# Actually, let's check: for each u, |S_u| = sum_{s in S_u} 1.
# On the other hand, sum_u |S_u| = sum_s |{u : N^-(s) subseteq N^+(u), u not in N^-[s]}|.
# Wait: if s in W_1, N^-(s) = {w}. Then u has N^-(s) subset N^+(u) iff u -> w!
# So s in W_1 appears in S_u for AT MOST d^-(w) vertices u!
# If s in W_k (k >= 2), N^-(s) has size k >= 2, and u -> N^-(s) means u is a common in-neighbor of all k vertices in N^-(s),
# wait: in general, let alpha(v) = |N^+(v) cap W_1| (number of W_1-children of v)!
# Then every u has |S_u cap W_1| <= sum_{w in N^+(u)} alpha(w), and summing over u:
#   sum_u |S_u cap W_1| <= sum_w d^-(w) * alpha(w).
# Wait: what about s in W_k (k >= 2)? If s in S_u, then ALL k in-neighbors of s lie in N^+(u), so
#   sum_u |S_u| <= sum_w d^-(w) * alpha(w) + ... NO, that's only if S_u subset W_1!
# Wait: in Lane 158/164/166/169/172, the exact double-counting identity is:
#   Every v has charge c0(v) = (something) with sum_v c0(v) = 0?
# Let's check: sum_v (d^+(v) - d^-(v)) = 0!
# For each s in V, how many u can have s in S_u?
#   s in S_u => N^-(s) subseteq N^+(u).
#   Since |N^-(s)| = d^-(s) >= 1, pick ANY w in N^-(s): then u in N^-(w), so AT MOST d^-(w) <= Delta^- vertices u!
#   Even better: sum_u d^+(u) = sum_u d^-(u)!
#   Wait: in Lane 164/166/169/172, alpha(v) = |N^-(v) cap W_1|? No, alpha(v) = number of W_1 out-neighbors of v?
#   Look at Lane 172's quote:
#   "forcing alpha(w_j) = 0 and >= 2 non-sending d^+=1 in-neighbors per w_j on Delta^- <= 8, so u sends +4/3 per out-arc with c1*(w_j) <= -3 < 0."
#   AHA!! READ THAT SENTENCE CAREFULLY!!
#   "forcing alpha(w_j) = 0" -> w_j is an OUT-NEIGHBOR of u in B5!
#   In B5, u has W = {w_1, w_2, w_3} and S_u = {s_{ij} : N^-(s_{ij}) = {w_i}, N^+(s_{ij}) = {w_j}, i != j}!
#   So each w_j has TWO in-neighbors s_{ij} (i != j) with d^+(s_{ij}) = 1 AND N^+(s_{ij}) = {w_j} AND s_{ij} in W_1!
#   Wait: if s_{ij} has N^-(s_{ij}) = {w_i}, then s_{ij} is a W_1 OUT-NEIGHBOR of w_i!
#   Wait: why did Lane 172 say alpha(w_j) = 0?!
#   Because alpha(v) = |N^-(v) cap ...|? NO! Look at the 3rd suite of Lane 172:
#   "W1(alpha=3), W2(alpha=4), W3(alpha=4) cap V0" and "generalized alpha >= 2 L1* Kill Shot on V1, d^+=1"!
#   OH!! alpha(v) = number of NON-W1 in-neighbors, OR alpha(v) = number of SENDING in-neighbors, OR alpha(v) = d^-(v) - ...!
#   Let's check! For u in W_1 (d^-(u)=1), how can alpha(u) = 3?!
#   WAIT A SECOND! If u in W_1 has d^-(u) = 1, then alpha(u) CANNOT be <= d^-(u)!
#   So alpha(u) MUST be a count of OUT-NEIGHBORS (or something independent of d^-(u)), e.g. alpha(u) = d^+(u)!!
#   NO! Wait: in B5, w_j has out-neighbors s_{ji} (2 of them!), so d^+(w_j) >= 2! How could alpha(w_j) = 0?!
#   WAIT A SECOND! In B5, every w_j has:
#   - 2 out-neighbors s_{ji} in S_u (each in W_1, d^-(s_{ji}) = 1)!
#   - 2 in-neighbors s_{ij} in S_u (each has d^+(s_{ij}) = 1)!
#   So what quantity is 0 for w_j, and can be 3 for u in W_1, and 4 for u in W_2, W_3?!
#   Think: in V_0/V_1 discharging (from Lane 158/164):
#   Let's check the initial charge!
print("Checking initial charge formula from Lane 172's exact numbers...")
