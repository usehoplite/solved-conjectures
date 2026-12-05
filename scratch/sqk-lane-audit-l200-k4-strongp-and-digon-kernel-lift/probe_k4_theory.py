import random, itertools

def get_qks(n, adj):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        indep = True
        n1 = mask
        for u in range(n):
            if mask & (1 << u):
                if adj[u] & mask:
                    indep = False
                    break
                n1 |= adj[u]
        if not indep:
            continue
        n2 = n1
        for u in range(n):
            if n1 & (1 << u):
                n2 |= adj[u]
        if n2 == full:
            qks.append((mask, n1))
    return qks

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if adj[u] & (1 << v):
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def has_sp_and_ks(n, adj, kmask):
    qks = get_qks(n, adj)
    full = (1 << n) - 1
    no_k = any((m & kmask) == 0 for m, _ in qks)
    sp_k_pairs = set()
    ks = False
    for i in range(len(qks)):
        m1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            m2, c2 = qks[j]
            if (m1 & m2) == 0 and (c1 | c2) == full:
                k1, k2 = m1 & kmask, m2 & kmask
                sp_k_pairs.add((min(k1, k2), max(k1, k2)))
                if (k1 | k2) == kmask:
                    ks = True
    return no_k, len(sp_k_pairs) > 0, ks, sp_k_pairs, qks

# 1. Generate adversarial Case A digraphs: K={0,1,2,3}, B=A0 cap A1 nonempty, B=>A2=>A3=>B
#    Specifically test when A0 and A1 have private vertices AND private out-neighbors in R!
rng = random.Random(202)
caseA_tested = 0
caseA_no_k = 0
caseA_ks_fail = 0
caseA_sp_fail = 0
caseA_ks_fail_examples = []

for trial in range(400):
    # n in 8..10: K={0,1,2,3}, B={4}, A2={5}, A3={6}, R={7..n-1}
    n = rng.choice([8, 9, 10])
    adj = [0] * n
    # K={0,1,2,3} out-kernel: every v in 4..n-1 gets at least one in-neighbor from K
    for v in range(4, n):
        # bias toward private out-neighbors of 0, 1, 2, 3
        if v == 4: kset = [0] if rng.random() < 0.7 else rng.sample([0,1,2,3], rng.randint(1,2))
        elif v == 5: kset = [2] if rng.random() < 0.7 else rng.sample([0,1,2,3], rng.randint(1,2))
        elif v == 6: kset = [3] if rng.random() < 0.7 else rng.sample([0,1,2,3], rng.randint(1,2))
        elif v == 7: kset = [1] # private out-neighbor of k1=1!
        else: kset = rng.sample([0,1,2,3], rng.randint(1,2))
        for k in kset:
            adj[k] |= (1 << v)
    # B={4} -> 0, 1; A2={5} -> 2; A3={6} -> 3
    adj[4] |= (1 << 0) | (1 << 1)
    adj[5] |= (1 << 2)
    adj[6] |= (1 << 3)
    # Also optionally let 5, 6, 7..n-1 point into 0 or 1 (to trigger KS failure like n=8!)
    for v in range(5, n):
        if rng.random() < 0.45:
            adj[v] |= (1 << 1)
        if rng.random() < 0.2:
            adj[v] |= (1 << 0)
    # Forced pure C3: 4 -> 5 -> 6 -> 4
    adj[4] |= (1 << 5)
    adj[5] |= (1 << 6)
    adj[6] |= (1 << 4)
    # Random arcs involving R={7..n-1}
    for u in range(4, n):
        for v in range(4, n):
            if u == v: continue
            if u in (4,5,6) and v in (4,5,6): continue
            if rng.random() < 0.35:
                adj[u] |= (1 << v)
    if not is_source_free(n, adj):
        continue
    caseA_tested += 1
    no_k, sp, ks, sp_k_pairs, qks = has_sp_and_ks(n, adj, 0b1111)
    if not no_k:
        caseA_no_k += 1
        if not sp:
            caseA_sp_fail += 1
            print("CASE A SP FAIL:", n, adj)
        if not ks:
            caseA_ks_fail += 1
            if len(caseA_ks_fail_examples) < 5:
                caseA_ks_fail_examples.append((n, adj, sp_k_pairs))

print(f"Case A probe: tested={caseA_tested}, no_k_qk={caseA_no_k}, ks_fail={caseA_ks_fail}, sp_fail={caseA_sp_fail}")
for idx, (n, adj, pairs) in enumerate(caseA_ks_fail_examples):
    print(f"  KS-fail #{idx+1} (n={n}): SP K-part pairs = {sorted([(bin(a), bin(b)) for a,b in pairs])[:6]}")

# 2. Analyze 4-block transversal problem (Case B: pairwise-disjoint A1, A2, A3, A4):
#    Can a 4-partite digraph on A1, A2, A3, A4 have EVERY 4-transversal non-1-OKP
#    WITHOUT having a 3-block complete one-way cycle Ai => Aj => Ak => Ai, AND without being a blowup of S4*?
#    Let's check for |A1|=|A2|=|A3|=|A4|=2? Too big; check for sizes (2,1,1,1) first!
def is_1okp_4(adj):
    # 4-vertex digraph is 1-OKP iff it has a kernel AND no pure C3
    full = 0b1111
    has_k = False
    for m in range(1, 16):
        indep = True
        cov = m
        for u in range(4):
            if m & (1 << u):
                if adj[u] & m:
                    indep = False
                    break
                cov |= adj[u]
        if indep and cov == full:
            has_k = True
            break
    if not has_k:
        return False
    for a, b, c in itertools.combinations(range(4), 3):
        eab, eba = bool(adj[a]&(1<<b)), bool(adj[b]&(1<<a))
        ebc, ecb = bool(adj[b]&(1<<c)), bool(adj[c]&(1<<b))
        eca, eac = bool(adj[c]&(1<<a)), bool(adj[a]&(1<<c))
        if (eab and not eba and ebc and not ecb and eca and not eac) or \
           (eba and not eab and eac and not eca and ecb and not ebc):
            return False
    return True

def induced_4(adj, verts):
    sub = [0]*4
    for i in range(4):
        for j in range(4):
            if i != j and (adj[verts[i]] & (1 << verts[j])):
                sub[i] |= (1 << j)
    return sub

# Check if we have a 4-vertex non-1-OKP digraph on {0,1,2,3}, and we add a 2nd vertex 4 in A_0:
# Can {0,1,2,3} be S4* and {4,1,2,3} be a pure-C3-containing digraph (NOT S4*)?
# Let's test!
s4_star = [6, 12, 9, 3] # 0->1,2; 1->2,3; 2->3,0; 3->0,1 => 0->1->2->3->0 + digons 0<->2, 1<->3
print("\nChecking S4* [6,12,9,3]:")
for u in range(4):
    print(f"  {u} -> {[v for v in range(4) if s4_star[u] & (1<<v)]}")
# In S4*, the induced subdigraph on {1,2,3} has 1<->3, 1->2, 2->3 (NOT a pure C3).
# If we add vertex 4 in A_0 such that {4,1,2,3} is non-1-OKP:
# Since {1,2,3} is NOT a pure C3, {4,1,2,3} is non-1-OKP iff either:
#   - {4,1,2,3} is S4* (same arcs as 0!) OR
#   - {4,1,2,3} has a pure C3 containing 4!
#   Wait: {1,2,3} has 1<->3 (digon!), 1->2 (one-way), 2->3 (one-way)!
#   Can 4 form a pure C3 with a pair from {1,2,3}?
#   YES: with {1,2} (4->1->2->4, one-way!) OR with {2,3} (4->2->3->4, one-way!)!
print("  In S4*, {1,2} is one-way (1->2) and {2,3} is one-way (2->3), so a second vertex 4 in A_0 CAN form a pure C3 with {1,2} or {2,3}!")
