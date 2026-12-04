import random
from fractions import Fraction
from itertools import combinations, product

def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))

def all_qks(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    qks = []
    def bt(idx, cur, forb):
        if idx == k:
            out1 = 0
            tmp = cur
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out1 |= (adj[v] & mask)
                tmp ^= lsb
            out2 = cur | out1
            tmp = out1
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out2 |= (adj[v] & mask)
                tmp ^= lsb
            if (out2 & mask) == mask:
                qks.append(cur)
            return
        v = verts[idx]
        bt(idx + 1, cur, forb)
        if not ((forb >> v) & 1) and (adj[v] & cur) == 0:
            bt(idx + 1, cur | (1 << v), forb | (adj[v] & mask))
    bt(0, 0, 0)
    return qks

def all_indep_sets(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    res = []
    def bt(idx, cur, forb):
        if idx == k:
            if cur: res.append(cur)
            return
        v = verts[idx]
        bt(idx + 1, cur, forb)
        if not ((forb >> v) & 1) and (adj[v] & cur) == 0:
            bt(idx + 1, cur | (1 << v), forb | (adj[v] & mask))
    bt(0, 0, 0)
    return res

def npp_closed(n, adj, S):
    n1 = 0
    tmp = S
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        n1 |= adj[u]
        tmp ^= lsb
    n2 = S | n1
    tmp = n1
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        n2 |= adj[u]
        tmp ^= lsb
    return n2

# Part 1: Check ALL n=4 source-free digraphs (incl. digons) for an IS Q, w in Delta(Q),
# and pushback w' onto U = V\Q (and also U = N^-(Q)) where EVERY Lemma-1 IS S subseteq U
# fails to have a B(S)-avoiding QK in H_2!
# Wait: for n=4, there are 2^12 = 4096 digraphs (fast!).
print("=== Part 1: Exhaustive check of ALL n=4 source-free digraphs (incl. digons) ===")
n4_fail_fullU = 0
n4_fail_incover = 0
n4_ex_incover = None
for bits in range(1 << 12):
    adj = [0] * 4
    idx = 0
    for i in range(4):
        for j in range(4):
            if i == j: continue
            if (bits >> idx) & 1:
                adj[i] |= (1 << j)
            idx += 1
    if not is_source_free(4, adj):
        continue
    # Check all nonempty IS Q of size 1, 2, 3
    for Q in range(1, 15):
        # check Q is IS
        is_is = True
        for q in range(4):
            if ((Q >> q) & 1) and (adj[q] & Q):
                is_is = False; break
        if not is_is: continue
        # Test uniform w on Q (and also corner weights if |Q|>=2, which reduces to smaller Q!)
        qs = [q for q in range(4) if (Q >> q) & 1]
        U_full = 15 ^ Q
        U_in = 0
        for u in range(4):
            if ((U_full >> u) & 1) and (adj[u] & Q):
                U_in |= (1 << u)
        for mode, U in [("V\\Q", U_full), ("N^-(Q)", U_in)]:
            # uniform pushback
            wp = [Fraction(0)] * 4
            for q in qs:
                ins = [u for u in range(4) if ((U >> u) & 1) and ((adj[u] >> q) & 1)]
                for u in ins: wp[u] += Fraction(1, len(qs) * len(ins))
            indep = all_indep_sets(4, adj, U)
            any_ok = False
            for S in indep:
                n1 = S
                for u in range(4):
                    if (S >> u) & 1: n1 |= (adj[u] & U)
                if sum(wp[u] for u in range(4) if (n1 >> u) & 1) * 2 <= 1:
                    continue
                H2 = 15 ^ npp_closed(4, adj, S)
                B = 0
                for v in range(4):
                    if ((H2 >> v) & 1) and (adj[v] & S): B |= (1 << v)
                if B == 0:
                    any_ok = True; break
                qks = all_qks(4, adj, H2)
                if any((qp & B) == 0 for qp in qks):
                    any_ok = True; break
            if not any_ok:
                if mode == "V\\Q": n4_fail_fullU += 1
                else:
                    n4_fail_incover += 1
                    if n4_ex_incover is None:
                        n4_ex_incover = (adj, Q, U)

print(f"n=4 exhaustive (all 4,096 digraphs incl. digons):")
print(f"  fail with U = V\\Q: {n4_fail_fullU}")
print(f"  fail with U = N^-(Q): {n4_fail_incover}")
if n4_ex_incover:
    adj, Q, U = n4_ex_incover
    print(f"  n=4 example for U=N^-(Q): adj={adj}, Q={[i for i in range(4) if (Q>>i)&1]}, U={[i for i in range(4) if (U>>i)&1]}")

# Check G5_PL1 (n=5, oriented, source-free) with BOTH U = V\Q AND U = N^-(Q)!
adj_g5 = [(1<<1)|(1<<3), (1<<4), (1<<0), 0, (1<<2)] # 0->{1,3}, 1->{4}, 2->{0}, 3->{}, 4->{2}
Q_g5 = (1<<3)|(1<<4)
for mode, U in [("V\\Q", 31 ^ Q_g5), ("N^-(Q)", (1<<0)|(1<<1))]:
    wp = [Fraction(0)] * 5
    for q in [3, 4]:
        ins = [u for u in range(5) if ((U >> u) & 1) and ((adj_g5[u] >> q) & 1)]
        for u in ins: wp[u] += Fraction(1, 2 * len(ins))
    indep = all_indep_sets(5, adj_g5, U)
    ok_list = []
    l1_list = []
    for S in indep:
        n1 = S
        for u in range(5):
            if (S >> u) & 1: n1 |= (adj_g5[u] & U)
        if sum(wp[u] for u in range(5) if (n1 >> u) & 1) * 2 <= 1:
            continue
        l1_list.append([i for i in range(5) if (S>>i)&1])
        H2 = 31 ^ npp_closed(5, adj_g5, S)
        B = sum(1<<v for v in range(5) if ((H2>>v)&1) and (adj_g5[v] & S))
        qks = all_qks(5, adj_g5, H2)
        if B == 0 or any((qp & B) == 0 for qp in qks):
            ok_list.append([i for i in range(5) if (S>>i)&1])
    print(f"G5_PL1 (n=5, ori) with U={mode}: Lemma-1 ISs={l1_list}, B-avoiding={ok_list}")

# Part 2: Can a SOURCE-FREE H_2 with |B|=2 and B subseteq N^+(H_2 \ B) have ZERO B-avoiding QKs?
print("\n=== Part 2: Source-free H_2 with |B|=2 and B subseteq N^+(H_2 \\ B) ===")
rng = random.Random(2026)
for allow_digons in [False, True]:
    found_sf_b2 = None
    tested = 0
    for n in range(5, 10):
        for _ in range(3000):
            adj = [0] * n
            p = rng.uniform(0.2, 0.5)
            for i in range(n):
                for j in range(i+1, n):
                    if allow_digons:
                        if rng.random() < p: adj[i] |= (1<<j)
                        if rng.random() < p: adj[j] |= (1<<i)
                    else:
                        r = rng.random()
                        if r < p: adj[i] |= (1<<j)
                        elif r < 2*p: adj[j] |= (1<<i)
            if not is_source_free(n, adj): continue
            # Pick B = {0, 1}
            B = (1<<0)|(1<<1)
            W = ((1<<n)-1) ^ B
            # Check B subseteq N^+(W)
            ok_in = all(any(((W>>w)&1) and ((adj[w]>>b)&1) for w in range(n)) for b in [0, 1])
            if not ok_in: continue
            tested += 1
            qks = all_qks(n, adj, (1<<n)-1)
            if not any((qp & B) == 0 for qp in qks):
                found_sf_b2 = (n, adj)
                break
        if found_sf_b2: break
    print(f"allow_digons={allow_digons}: tested={tested}, found source-free H_2 with |B|=2 & 0 B-avoiding QKs? {found_sf_b2 is not None}")
    if found_sf_b2:
        n, adj = found_sf_b2
        print(f"  n={n}, B={{0,1}}, adj={adj}")
