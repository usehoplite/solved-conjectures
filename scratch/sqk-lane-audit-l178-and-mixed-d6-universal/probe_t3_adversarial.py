import random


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
    uadj = [0] * n
    for u in range(n):
        uadj[u] = adj_mask[u]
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


def check_all(n, adj_mask):
    radj_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj_mask[u] >> v) & 1:
                radj_mask[v] |= (1 << u)
    indep = all_indep_sets(n, adj_mask)
    out_qks = [m for m in indep if is_out_qk(n, adj_mask, m)]
    in_qks = [m for m in indep if is_out_qk(n, radj_mask, m)]

    p4_ex = False
    p4_all = True
    for R in in_qks:
        np = 0
        m = R
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            np |= adj_mask[u]
        np &= ~R
        if np.bit_count() >= R.bit_count():
            p4_ex = True
        else:
            p4_all = False

    p8_disj = any((q & r) == 0 for q in out_qks for r in in_qks)
    # Also check: exists disjoint out-QK Q and out-QK Q2?
    two_disj_out = any((q1 & q2) == 0 for q1 in out_qks for q2 in out_qks)
    # Also check: exists small out-QK Q (2|Q|<=n) AND small in-QK R (2|R|<=n) that are disjoint?
    p8_small_disj = any((q & r) == 0 for q in out_qks if 2 * q.bit_count() <= n for r in in_qks if 2 * r.bit_count() <= n)
    return p4_ex, p4_all, p8_disj, p8_small_disj, two_disj_out, len(out_qks), len(in_qks)


# 1. Test explicit oriented SC digraph 0 -> 1 -> {2,3,4} -> 0 (n=5)
adj_5 = [1 << 1, (1 << 2) | (1 << 3) | (1 << 4), 1 << 0, 1 << 0, 1 << 0]
assert is_sc(5, adj_5)
print("Blown-up C3 (0->1->{2,3,4}->0):", check_all(5, adj_5))

# 2. Test P_7^+ (Paley 7 plus a vertex v* with arcs? Wait: make it SC by adding 1 arc from v* to 0 and all of P7 to v*!)
adj_p7p = [0] * 8
for u in range(7):
    for s in (1, 2, 4):
        adj_p7p[u] |= (1 << ((u + s) % 7))
    adj_p7p[u] |= (1 << 7)  # all of P7 -> 7
adj_p7p[7] = 1 << 0  # 7 -> 0 (oriented SC!)
assert is_sc(8, adj_p7p)
print("SC P_7^+ (P7 -> 7 -> 0):", check_all(8, adj_p7p))

# 3. Test 2000 non-Hamiltonian random SC digraphs (ear-decomposition / random Erdos-Renyi conditioned on SC)
random.seed(2026)
tested = 0
fails = {"P4_ex": None, "P4_all": None, "P8_disj": None, "P8_small_disj": None, "two_disj_out": None}
for trial in range(8000):
    n = random.randint(5, 10)
    oriented = (trial % 2 == 0)
    p = random.uniform(0.25, 0.55)
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            if oriented and ((adj[v] >> u) & 1):
                continue
            if random.random() < p:
                adj[u] |= (1 << v)
    if not is_sc(n, adj):
        continue
    tested += 1
    p4_ex, p4_all, p8_disj, p8_small_disj, two_disj_out, no, ni = check_all(n, adj)
    vals = {"P4_ex": p4_ex, "P4_all": p4_all, "P8_disj": p8_disj, "P8_small_disj": p8_small_disj, "two_disj_out": two_disj_out}
    for k, ok in vals.items():
        if not ok and fails[k] is None:
            fails[k] = (n, oriented, no, ni, [[v for v in range(n) if (adj[u] >> v) & 1] for u in range(n)])

print(f"\nRandom non-Hamiltonian SC digraphs tested: {tested}")
for k, v in fails.items():
    if v is None:
        print(f"  {k:14s}: 0 counterexamples!")
    else:
        print(f"  {k:14s}: REFUTED (n={v[0]}, ori={v[1]}, n_out={v[2]}, n_in={v[3]}), adj={v[4]}")
