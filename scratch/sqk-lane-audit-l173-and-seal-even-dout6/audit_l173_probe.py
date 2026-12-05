from fractions import Fraction
from itertools import combinations

# 1. Verify exact 35 feasible tuples in New Thm B (even-n, D+ <= 6, d+(v) = 2)
tuples_b = []
for c in range(0, 6):
    for a in range(0, 6 - c):
        for b in range(0, 6 - c):
            for u in range(2, a + b + c - 4):
                tuples_b.append((a, b, c, u))
print(f"New Thm B feasible tuples (a,b,c,u) with r1,r2>=1, u>=2: {len(tuples_b)}")
assert len(tuples_b) == 35
assert all(a >= 2 and b >= 2 and c <= 3 and 2 <= u <= 5 - c for a, b, c, u in tuples_b)
print("  All 35 satisfy a,b>=2, c<=3, 2<=u<=5-c.")

# 2. Construct explicit oriented SF sink-free counterexample to |I_bad| <= |Z*_deg1|
def build_shared_out_counterexample(k=4):
    n = 7 + 2 * k
    v, w, s1, s2, s3, a1 = 0, 1, 2, 3, 4, 5
    zs = list(range(6, 6 + k))
    x = 6 + k
    ys = list(range(6 + k + 1, 6 + 2 * k + 1))
    adj = [set() for _ in range(n)]
    adj[v].add(w)
    for s in [s1, s2, s3]:
        adj[w].add(s)
    adj[s1].add(a1)
    adj[s2].add(v)
    adj[s3].add(v)
    for z in zs:
        adj[a1].add(z)
    for i, z in enumerate(zs):
        adj[z].add(x)
        adj[z].add(ys[i])
    adj[x].add(v)
    for y in ys:
        adj[y].add(v)
    return n, adj, v, s1, zs, x, ys

def analyze_ce(k):
    n, adj, v, s1, zs, x, ys = build_shared_out_counterexample(k)
    radj = [set() for _ in range(n)]
    for u in range(n):
        for t in adj[u]:
            radj[t].add(u)
    for u in range(n):
        assert u not in adj[u]
        assert len(adj[u]) >= 1 and len(radj[u]) >= 1
        for t in adj[u]:
            assert u not in adj[t]
    Nv_closed = {v} | adj[v]
    H0 = set(range(n)) - Nv_closed
    S_init_v = {u for u in H0 if radj[u].issubset(Nv_closed)}
    U_v = {t for u in S_init_v for t in adj[u] if t in H0}
    R1 = H0 - S_init_v - U_v
    Ns1_closed = {s1} | adj[s1]
    S_init_s1 = {u for u in set(range(n)) - Ns1_closed if radj[u].issubset(Ns1_closed)}
    Z_star = S_init_s1 & R1
    Z_deg1 = {z for z in Z_star if len(adj[z] & R1) == 1}
    R = set(R1)
    Q0_2 = set()
    P0_2 = set()
    while True:
        cand = [z for z in (Z_star & R) if len(adj[z] & R) >= 2]
        if not cand:
            break
        z = min(cand)
        Q0_2.add(z)
        out = adj[z] & R
        P0_2 |= out
        R -= ({z} | out)
    Z_rem_deg1 = {z for z in (Z_star & R) if len(adj[z] & R) == 1}
    Z_rem = Z_star & R
    R2 = R - Z_rem
    Q0 = {s1} | Q0_2
    reach2_Q0 = set(Q0)
    r1 = {t for q in Q0 for t in adj[q]}
    r2 = {t for q in r1 for t in adj[q]}
    reach2_Q0 |= r1 | r2
    I_bad = {u for u in R2 if not (radj[u] & R2) and not (adj[u] & R2) and u not in reach2_Q0}
    min_Q2 = k
    actual_2Q = 2 * (len(S_init_v) + min_Q2)
    claimed_bound = n + (len(S_init_v) - len(U_v) - len(adj[v]) - 1) - len(Z_star) + len(Z_deg1)
    repaired_bound = n + (len(S_init_v) - len(U_v) - len(adj[v]) - 1) - len(Z_star) + len(I_bad)
    print(f"k={k}, n={n}: |Z*|={len(Z_star)}, |Z*_deg1|={len(Z_deg1)}, |Z_rem_deg1|={len(Z_rem_deg1)}, |I_bad|={len(I_bad)}")
    print(f"  min 2|Q| (extending S_init(v)) = {actual_2Q}, L173 claimed bound (using |Z*_deg1|) = {claimed_bound} (VIOLATION +{actual_2Q - claimed_bound})")
    print(f"  True repaired bound (using |I_bad| <= |Z_rem_deg1|) = {repaired_bound}")

for k in [2, 3, 4]:
    analyze_ce(k)
