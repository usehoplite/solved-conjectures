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


def test_digraph(name, n, adj_mask):
    radj_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj_mask[u] >> v) & 1:
                radj_mask[v] |= (1 << u)
    indep = all_indep_sets(n, adj_mask)
    out_qks = [m for m in indep if is_out_qk(n, adj_mask, m)]
    in_qks = [m for m in indep if is_out_qk(n, radj_mask, m)]
    both_qks = [m for m in out_qks if is_out_qk(n, radj_mask, m)]

    # P4_exists: exists rev-QK R with |N+(R)| >= |R|
    # P4_all: for ALL rev-QKs R, |N+(R)| >= |R|?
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

    # P7_any: exists simultaneous out-QK and in-QK
    # P7_small: exists simultaneous out-QK and in-QK with 2|Q| <= n
    p7_any = len(both_qks) > 0
    p7_small = any(2 * m.bit_count() <= n for m in both_qks)

    # P8_disj: exists disjoint out-QK Q and in-QK R (Q & R == 0)
    p8_disj = any((q & r) == 0 for q in out_qks for r in in_qks)

    return {
        "name": name, "n": n,
        "n_out": len(out_qks), "n_in": len(in_qks), "n_both": len(both_qks),
        "min_both": min((m.bit_count() for m in both_qks), default=None),
        "P4_ex": p4_ex, "P4_all": p4_all, "P7_any": p7_any, "P7_small": p7_small, "P8_disj": p8_disj
    }


# 1. Test F_21 (Z_21 with steps {1, 4, 16}, 3-regular oriented)
# Note: n=21 has too many IS for naive bt, so check explicit symmetric QKs and random/greedy checks!
n21 = 21
adj21 = [0] * 21
radj21 = [0] * 21
for u in range(21):
    for s in (1, 4, 16):
        v = (u + s) % 21
        adj21[u] |= (1 << v)
        radj21[v] |= (1 << u)
# Check Q = {0, 3, 6, 9, 12, 15, 18}? No, 3-0=3 not in {1,4,16}, so {0,3,6,9,12,15,18} is IS of size 7!
Q7 = sum(1 << (3 * i) for i in range(7))
print("F_21 Q7 (size 7<=10) out-QK:", is_out_qk(21, adj21, Q7), "in-QK:", is_out_qk(21, radj21, Q7))
Q7_shift = sum(1 << (3 * i + 1) for i in range(7))
print("F_21 Q7_shift disjoint:", (Q7 & Q7_shift) == 0, "out-QK:", is_out_qk(21, adj21, Q7_shift), "in-QK:", is_out_qk(21, radj21, Q7_shift))

# 2. Search for counterexamples to P4_ex, P7_any, P7_small, P8_disj on asymmetric SC digraphs (n=5..11)!
random.seed(999)
fails = {k: None for k in ["P4_ex", "P4_all", "P7_any", "P7_small", "P8_disj"]}
checked = 0
for trial in range(4000):
    n = random.randint(5, 10)
    oriented = (trial % 3 != 0)
    # Use asymmetric degree profiles (e.g. random sparse SC digraphs with low p)
    p = random.uniform(0.15, 0.45)
    adj = [0] * n
    # Start with a directed Hamiltonian cycle to guarantee SC
    for i in range(n):
        adj[i] |= (1 << ((i + 1) % n))
    # Add random chords (possibly biased toward a few hubs)
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            if oriented and ((adj[v] >> u) & 1):
                continue
            if random.random() < p:
                adj[u] |= (1 << v)
    checked += 1
    res = test_digraph(f"sc_{trial}_n{n}_{'ori' if oriented else 'dig'}", n, adj)
    for k in fails:
        if not res[k] and fails[k] is None:
            fails[k] = (res, [bin(x).count("1") for x in adj], [[v for v in range(n) if (adj[u] >> v) & 1] for u in range(n)])

print(f"\nChecked {checked} SC digraphs (n=5..10):")
for k, v in fails.items():
    if v is None:
        print(f"  {k:10s}: 0 counterexamples!")
    else:
        print(f"  {k:10s}: REFUTED by {v[0]['name']} (n={v[0]['n']}, n_out={v[0]['n_out']}, n_in={v[0]['n_in']}, n_both={v[0]['n_both']}, min_both={v[0]['min_both']})")
        print(f"    adj = {v[2]}")
