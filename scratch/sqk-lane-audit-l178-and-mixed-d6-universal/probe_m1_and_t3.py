import random
from fractions import Fraction

# === PART 1: Exact Global Slack check for 6-out-regular with max ell(w) <= 1 ===
print("=== PART 1: 6-out-regular with ell(w) <= 1 Global Slack ===")
# Every vertex has d+(v) = 6, ell(v) in {0, 1}, |S_init(v)| >= 17.
# tau(v) = 36 + sum_{w in N+(v)} ell(w) - 2|S_init(v)| <= 2 + sum_{w in N+(v)} ell(w) <= 8.
# Sum over v: sum_v tau(v) <= 2n + sum_{x in Z+} d-(x).
# Also sum_v tau(v) = sum_{x in W>=2} C(x), where
#   C(x) >= ((d-(x) - 2) / d-(x)) * sum_{u in N-(x)} d-(u)  for 2 <= d-(x) <= 10,
#   C(x) = sum_{u in N-(x)} d-(u)                           for d-(x) >= 11 (since d-(x)-2 >= 9 > 8 >= tau(v)!).
# Let w1 = |W1|/n = |Z+|/n (since each leaf has a unique parent in Z+ and each w in Z+ has ell(w)=1!).
# Wait: check if sum_{x in W>=2} C(x) > 2n + sum_{x in Z+} d-(x) ALWAYS!
# Let's test worst-case degree distributions:
# Suppose W1 has fraction w1, all of W1 points into Z+ (giving 6*w1 arcs of weight d-(u)=1 into Z+).
# Remaining arcs from W>=2 have total 6*(1 - w1), each of weight d-(u) >= 2!
# Suppose a fraction alpha of W>=2 has d-(x) = 2 (in Z0), and Z+ (fraction w1) has all the remaining in-degree:
# Wait: total in-degree of Z+ is at most 6 - w1 - 2*(1 - 2*w1) = 4 + 3*w1 (if Z+ <= W>=2 and Z0 \ W1 has d-=2).
# Let's check for each w1 in [0, 0.5]:
best_gap = Fraction(100, 1)
best_w1 = None
for k in range(1, 50):
    w1 = Fraction(k, 100)
    # Suppose Z+ <= W>=2 has size w1, and receives ALL 6*w1 arcs from W1 (weight 1) plus (D_Z - 6*w1) arcs from W>=2 (weight >= 2).
    # Wait: what is the max possible D_Z = sum_{x in Z+} d-(x) / n?
    # Remaining vertices in W>=2 \ Z+ have size (1 - 2*w1) and each has d- >= 2, so D_Z <= 6 - w1 - 2*(1 - 2*w1) = 4 + 3*w1.
    # Even better: for any D_Z in [2*w1, 4 + 3*w1]:
    # Average d- on Z+ is D_Z / w1.
    # Lower bound on sum_{x in Z+} C(x):
    #   sum_{u in N-(Z+)} d-(u) >= 1 * min(D_Z, 6*w1) + 2 * max(0, D_Z - 6*w1).
    #   Wait: multiply by ((d-2)/d) if d <= 10, or 1 if d >= 11.
    # And vertices in W>=2 \ Z+ have sum (d-2) = (6 - w1 - D_Z) - 2*(1 - 2*w1) = 4 + 3*w1 - D_Z, contributing >= 2*(4 + 3*w1 - D_Z) (if from W>=2) or 1*(...) if from W1!
    # To be completely conservative, put ALL 6*w1 arcs from W1 into whichever has largest (d-2)/d (which is Z+ if d_Z >= 11!).
    D_Z = 4 + 3 * w1
    avg_dZ = D_Z / w1
    # If all x in Z+ have d-(x) = avg_dZ:
    mult = Fraction(1) if avg_dZ >= 11 else (avg_dZ - 2) / avg_dZ
    w1_arcs_in_Z = min(D_Z, 6 * w1)
    w2_arcs_in_Z = max(Fraction(0), D_Z - 6 * w1)
    C_Z = mult * (1 * w1_arcs_in_Z + 2 * w2_arcs_in_Z)
    # RHS upper bound: 2 + D_Z
    gap = C_Z - (2 + D_Z)
    if gap < best_gap:
        best_gap = gap
        best_w1 = (w1, D_Z, avg_dZ, C_Z, 2 + D_Z, gap)
print(f"Worst-case (C_Z - (2 + D_Z)) at max D_Z: {float(best_gap):.4f} at w1={best_w1[0]}, D_Z={best_w1[1]}, avg_dZ={float(best_w1[2]):.2f}, C_Z={float(best_w1[3]):.2f}, UB={float(best_w1[4]):.2f}")

# === PART 2: Adversarial search for P4_ex and P8_disj in Target 3 ===
print("\n=== PART 2: Adversarial Target 3 search (P4_ex & P8_disj) ===")

def is_out_qk(n, adj_mask, mask):
    r1 = mask
    m = mask
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        r1 |= adj_mask[u]
    r2 = r1
    m = r1
    while m:
        u = (m & -m).bit_length() - 1
        m &= m - 1
        r2 |= adj_mask[u]
    return r2 == (1 << n) - 1

def all_indep_sets(n, adj_mask):
    uadj = [adj_mask[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if (adj_mask[u] >> v) & 1:
                uadj[v] |= (1 << u)
    res = []
    def bt(i, mask, forb):
        if i == n:
            if mask:
                res.append(mask)
            return
        bt(i + 1, mask, forb)
        if not ((forb >> i) & 1):
            bt(i + 1, mask | (1 << i), forb | uadj[i])
    bt(0, 0, 0)
    return res

def is_sc(n, adj_mask):
    full = (1 << n) - 1
    for s in range(n):
        seen = 1 << s
        front = seen
        while front:
            nxt = 0
            m = front
            while m:
                u = (m & -m).bit_length() - 1
                m &= m - 1
                nxt |= adj_mask[u]
            front = nxt & ~seen
            seen |= front
        if seen != full:
            return False
    return True

# Test P_7^+ style constructions (strongly connected, with a bottleneck vertex or hub!)
# Also test random SC digraphs with HUGE out-degree skew (many d+=1 vertices pointing to 1-2 hubs)!
random.seed(777)
p4_ex_fail = None
p8_disj_fail = None
tested = 0
for trial in range(5000):
    n = random.randint(6, 11)
    k_hubs = random.randint(1, 3)
    adj = [0] * n
    # Hubs 0..k_hubs-1 have rich out-neighborhoods; non-hubs k_hubs..n-1 mostly have d+=1 into hubs!
    for u in range(k_hubs):
        for v in range(n):
            if u != v and random.random() < 0.45:
                adj[u] |= (1 << v)
    for u in range(k_hubs, n):
        v = random.randrange(k_hubs)
        adj[u] |= (1 << v)
        if random.random() < 0.15:
            v2 = random.randrange(n)
            if v2 != u:
                adj[u] |= (1 << v2)
    if not is_sc(n, adj):
        continue
    tested += 1
    radj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                radj[v] |= (1 << u)
    indep = all_indep_sets(n, adj)
    out_qks = [m for m in indep if is_out_qk(n, adj, m)]
    in_qks = [m for m in indep if is_out_qk(n, radj, m)]
    p4_ex = False
    for R in in_qks:
        np = 0
        m = R
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            np |= adj[u]
        np &= ~R
        if np.bit_count() >= R.bit_count():
            p4_ex = True
            break
    if not p4_ex and p4_ex_fail is None:
        p4_ex_fail = (n, [[v for v in range(n) if (adj[u] >> v) & 1] for u in range(n)])
    if not any((q & r) == 0 for q in out_qks for r in in_qks) and p8_disj_fail is None:
        p8_disj_fail = (n, [[v for v in range(n) if (adj[u] >> v) & 1] for u in range(n)])

print(f"Skewed hub-leaf SC digraphs tested: {tested}")
print("  P4_ex fail:", p4_ex_fail)
print("  P8_disj fail:", p8_disj_fail)
