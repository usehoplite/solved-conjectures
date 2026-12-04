from fractions import Fraction
from itertools import combinations

def max_antichain_v0(d_out):
    """
    For v in V_0 on even n with N^+(v) = {w_1, ..., w_{d_out}}:
    By Clean-Dom, w_1 not in N^+(S_v).
    Every s in S_v has:
      A = N^-(s) nonempty subset of {1, ..., d_out}
      B = N^+(s) nonempty subset of {0, 2, ..., d_out} (where 0 = v)
      A cap B = empty (oriented).
    By Even-n Dominated-Twin Exclusion, no two distinct s1, s2 in S_v satisfy
      A1 >= A2 and B1 <= B2.
    Equivalently, we want the maximum antichain in the poset P where
      (A2, B2) <= (A1, B1) iff A2 <= A1 and B2 >= B1.
    By Dilworth / bipartite max independent set in the comparability graph (or max matching in split bipartite graph),
    let's compute the EXACT maximum antichain size using Hopcroft-Karp / max matching on the transitive closure!
    """
    elems = []
    for a_mask in range(1, 1 << d_out):
        A = {i + 1 for i in range(d_out) if (a_mask >> i) & 1}
        out_pool = [0] + list(range(2, d_out + 1))
        for b_mask in range(1, 1 << len(out_pool)):
            B = {out_pool[i] for i in range(len(out_pool)) if (b_mask >> i) & 1}
            if A.isdisjoint(B):
                elems.append((frozenset(A), frozenset(B)))
    # Build comparability DAG: u < v iff A_u <= A_v and B_u >= B_v and u != v
    n = len(elems)
    adj = [[] for _ in range(n)]
    for i in range(n):
        Ai, Bi = elems[i]
        for j in range(n):
            if i == j:
                continue
            Aj, Bj = elems[j]
            if Ai <= Aj and Bj <= Bi:
                adj[i].append(j)
    # Max antichain in poset = n - max matching in bipartite graph (i_L -> j_R for i < j)
    match_r = [-1] * n
    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False
    matching = 0
    for i in range(n):
        vis = [False] * n
        if dfs(i, vis):
            matching += 1
    max_ac = n - matching
    return n, max_ac

for d_out in (1, 2, 3, 4):
    n_poset, max_ac = max_antichain_v0(d_out)
    needed = d_out + 3  # even n, V_0: |S_v| >= d^+(v) + 2 + 1
    status = "IMPOSSIBLE!" if max_ac < needed else f"possible (slack={max_ac - needed})"
    print(f"Even-n V_0, d^+={d_out}: poset_size={n_poset}, max_antichain={max_ac}, needed |S_v|>={needed} -> {status}")

# Also check Even-n Delta<=8 discharging with:
# - V_0 has d^+ >= 3 (PROVED!)
# - W1 with c0>0 sends 1; W1 cap V0 with c0=0 (alpha=4) sends 1/2
# - W2 with c0>0 sends 1
# - W3 with c0>0 sends 1
# - W4 cap V0 with c0>0 sends 1/2
print("\n=== Even-n Delta<=8 with V_0 d^+>=3 and W1(alpha=4,V0)->1/2 ===")
Delta, e = 8, 1
def send_amt(d_in, alpha, is_v1):
    c0 = alpha - d_in - 3 - is_v1
    if d_in == 1:
        if c0 > 0: return Fraction(1)
        if c0 == 0 and is_v1 == 0: return Fraction(1, 2)
        return Fraction(0)
    if d_in in (2, 3) and c0 > 0:
        return Fraction(1)
    if d_in == 4 and is_v1 == 0 and c0 > 0:
        return Fraction(1, 2)
    return Fraction(0)

res_senders = []
res_receivers = []
for d_in in range(1, Delta + 1):
    for alpha in range(0, Delta + 1):
        if d_in == 1 and alpha == 0: continue
        for is_v1 in (0, 1):
            c0 = Fraction(alpha - d_in - 3 - is_v1)
            # max incoming per in-neighbor u with d_in(u) >= alpha (== alpha if d_in==1)
            max_in = Fraction(0)
            for u_din in range(alpha, Delta + 1):
                if d_in == 1 and u_din != alpha: continue
                for u_alpha in range(1 if u_din == 1 else 0, Delta + 1):
                    for u_v1 in (0, 1):
                        s = send_amt(u_din, u_alpha, u_v1)
                        if s > max_in: max_in = s
            in_ch = d_in * max_in
            s_out = send_amt(d_in, alpha, is_v1)
            min_dout = 3 if is_v1 == 0 else 1
            if s_out > 0:
                for d_out in range(min_dout, Delta + 1):
                    c1 = c0 + in_ch - d_out * s_out
                    if c1 > 0:
                        res_senders.append((d_in, alpha, is_v1, d_out, c0, in_ch, c1))
            else:
                c1 = c0 + in_ch
                if c1 > 0:
                    res_receivers.append((d_in, alpha, is_v1, c0, in_ch, c1))

print(f"Residual receivers: {len(res_receivers)}")
for r in res_receivers: print("  RECV:", r)
print(f"Residual senders: {len(res_senders)}")
for s in res_senders:
    print(f"  SENDER: d_in={s[0]}, alpha={s[1]}, V{s[2]}, d_out={s[3]}, c0={s[4]}, in={s[5]}, c1={s[6]}")
