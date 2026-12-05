import random
from fractions import Fraction
from probe_target1_3 import all_qks, n_plus_closed, exact_simplex_max

def inspect_k4(name, n, adj):
    print(f"\n=== {name} (n={n}) ===")
    qks = all_qks(adj, n)
    k_inter = sorted(set(sum(1 << x for x in q if x < 4) for q in qks))
    print(f"  #QKs={len(qks)}, K-intersections={[bin(m)[2:].zfill(4) for m in k_inter]}")
    # Print A_i = N^-(i) for i in 0..3
    for i in range(4):
        Ai = [u for u in range(n) if (adj[u] >> i) & 1]
        out_i = [u for u in range(n) if (adj[i] >> u) & 1]
        print(f"  k_{i}: A_{i}=N^-(k_{i})={Ai}, N^+(k_{i})={out_i}")
    # Find all Strong P pairs
    full = (1 << n) - 1
    sp_pairs = []
    for i in range(len(qks)):
        s1 = set(qks[i])
        c1 = n_plus_closed(adj, qks[i])
        for j in range(i+1, len(qks)):
            if not (s1 & set(qks[j])):
                if (c1 | n_plus_closed(adj, qks[j])) == full:
                    sp_pairs.append((qks[i], qks[j]))
    print(f"  #Strong-P pairs={len(sp_pairs)}")
    for q1, q2 in sp_pairs[:3]:
        k1 = [x for x in q1 if x < 4]
        k2 = [x for x in q2 if x < 4]
        print(f"    SP pair: Q1={q1} (K:{k1}), Q2={q2} (K:{k2})")

inspect_k4("NO-KSPLIT ori n=10", 10, [768, 80, 160, 0, 41, 578, 20, 520, 8, 64])
inspect_k4("NO-KSPLIT gen n=8", 8, [128, 32, 192, 144, 41, 195, 21, 0])
inspect_k4("NO-KSPLIT gen-S4* n=8", 8, [16, 32, 64, 160, 99, 18, 166, 26])

# Also test DMK(S4*) explicitly
dmk_s4 = [0]*8
# H = {0,1,2,3} = S4*: 0->1,2; 1->2,3; 2->3,0; 3->0,1; K = {4,5,6,7}
# Wait: let K = {0,1,2,3}, H = {4,5,6,7}
for i in range(4):
    dmk_s4[i] |= (1 << (4 + i))
    dmk_s4[4 + i] |= (1 << i)
    dmk_s4[4 + i] |= (1 << (4 + (i + 1) % 4)) | (1 << (4 + (i + 2) % 4))
inspect_k4("DMK(S4*) n=8", 8, dmk_s4)

# Target 3: Check exact JSS on DMK(P7) and test whether I in QK(D-K) can fail to extend to QK(D)
print("\n=== Target 3: DMK(P7) Exact JSS ===")
m = 7
n = 14
adj_p7 = [0]*n
qr = {1, 2, 4}
for i in range(m):
    for j in range(m):
        if (j - i) % m in qr:
            adj_p7[i] |= (1 << j)
    adj_p7[i] |= (1 << (m + i))
    adj_p7[m + i] |= (1 << i)
qks_p7 = all_qks(adj_p7, n)
print(f"DMK(P7) #QKs = {len(qks_p7)}")
disj_p7 = sum(1 for i in range(len(qks_p7)) for j in range(i+1, len(qks_p7)) if not (set(qks_p7[i]) & set(qks_p7[j])))
print(f"DMK(P7) #disjoint QK pairs = {disj_p7}")
# Check uniform over the 7 minimal QKs Q_i = {i} u {m+j : j in N^-(i)}
min_qks = []
for i in range(m):
    q = [i] + [m + j for j in range(m) if (adj_p7[j] >> i) & 1]
    assert tuple(sorted(q)) in qks_p7
    min_qks.append(q)
max_in = max(Fraction(sum(1 for q in min_qks if v in q), m) for v in range(n))
min_cov = min(Fraction(sum(1 for q in min_qks if (n_plus_closed(adj_p7, q) >> v) & 1), m) for v in range(n))
print(f"DMK(P7) 7-QK uniform lottery: max_in={max_in}, min_cov={min_cov}")

# Check if p*delta_K + (1-p)*nu is optimal or if p=0 is already optimal!
# Also check if a QK I of D-K can fail to extend to a QK of D when K is a general out-kernel:
rng = random.Random(300)
unext_cnt = 0
for trial in range(200):
    nn = 8
    kk = 3
    ad = [0]*nn
    for u in range(kk, nn):
        for k in rng.sample(range(kk), rng.randint(1, kk)):
            ad[k] |= (1 << u)
        for k in range(kk):
            if rng.random() < 0.35:
                ad[u] |= (1 << k)
        for v in range(kk, nn):
            if u != v and rng.random() < 0.45:
                ad[u] |= (1 << v)
    # ensure source-free on K
    for k in range(kk):
        if not any((ad[u] >> k) & 1 for u in range(kk, nn)):
            ad[rng.randint(kk, nn-1)] |= (1 << k)
    # get QKs of D-K (shifted)
    sub_ad = [((ad[u] >> kk)) for u in range(kk, nn)]
    sub_qks = all_qks(sub_ad, nn - kk)
    full_qks = all_qks(ad, nn)
    for sq in sub_qks:
        sq_set = set(x + kk for x in sq)
        # can sq_set be extended by a subset of K to a QK of D?
        ext = any((set(q) - set(range(kk))) == sq_set for q in full_qks)
        if not ext:
            unext_cnt += 1
            break
print(f"General kernel-bearing (n=8, |K|=3): {unext_cnt}/200 have a QK of D-K that CANNOT extend by subset of K to a QK of D!")
