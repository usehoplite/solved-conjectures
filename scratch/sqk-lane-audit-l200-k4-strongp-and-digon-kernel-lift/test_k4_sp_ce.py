from fractions import Fraction

def build_d14():
    # K = {0, 1, 2, 3}
    # A = {4, 5, 6}: 1<->4, 2<->5, 3<->6, 4->5->6->4, {4,5,6} -> 0
    # P = {7..13}: P7 tournament, 0 -> P
    n = 14
    adj = [0] * n
    for j in range(7, 14):
        adj[0] |= (1 << j)
    # digons 1<->4, 2<->5, 3<->6
    adj[1] |= (1 << 4); adj[4] |= (1 << 1)
    adj[2] |= (1 << 5); adj[5] |= (1 << 2)
    adj[3] |= (1 << 6); adj[6] |= (1 << 3)
    # pure C3: 4->5->6->4
    adj[4] |= (1 << 5)
    adj[5] |= (1 << 6)
    adj[6] |= (1 << 4)
    # {4,5,6} -> 0
    adj[4] |= (1 << 0)
    adj[5] |= (1 << 0)
    adj[6] |= (1 << 0)
    # P7 on 7..13
    for i in range(7):
        for d in (1, 2, 4):
            j = (i + d) % 7
            adj[7 + i] |= (1 << (7 + j))
    return n, adj, 0b1111

def is_source_free(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in range(n):
            if adj[u] & (1 << v):
                in_deg[v] += 1
    return all(d >= 1 for d in in_deg)

def is_out_kernel(n, adj, kmask):
    full = (1 << n) - 1
    cov = kmask
    for u in range(n):
        if kmask & (1 << u):
            if adj[u] & kmask:
                return False
            cov |= adj[u]
    return cov == full

def is_irredundant_kernel(n, adj, kmask):
    if not is_out_kernel(n, adj, kmask):
        return False
    for u in range(n):
        if kmask & (1 << u):
            if is_out_kernel(n, adj, kmask ^ (1 << u)):
                return False
    return True

def get_qks(n, adj):
    full = (1 << n) - 1
    # Use independent-set backtracking so it's fast for n=14..18
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] & (1 << v)) or (adj[v] & (1 << u)):
                undir[u] |= (1 << v)
    qks = []
    def bt(idx, mask, n1, forbidden):
        if idx == n:
            if mask == 0:
                return
            n2 = n1
            m = n1
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                n2 |= adj[u]
                m ^= lsb
            if n2 == full:
                qks.append((mask, n1))
            return
        # branch 1: skip idx
        bt(idx + 1, mask, n1, forbidden)
        # branch 2: take idx if not forbidden
        if not (forbidden & (1 << idx)):
            bt(idx + 1, mask | (1 << idx), n1 | (1 << idx) | adj[idx], forbidden | undir[idx])
    bt(0, 0, 0, 0)
    return qks

n, adj, kmask = build_d14()
sf = is_source_free(n, adj)
irred = is_irredundant_kernel(n, adj, kmask)
qks = get_qks(n, adj)
full = (1 << n) - 1
sp_pairs = []
for i in range(len(qks)):
    m1, c1 = qks[i]
    for j in range(i + 1, len(qks)):
        m2, c2 = qks[j]
        if (m1 & m2) == 0 and (c1 | c2) == full:
            sp_pairs.append((m1, m2))

print(f"D14 (|K|=4): n={n}, source_free={sf}, irred_kernel={irred}, |QKs|={len(qks)}, SP_pairs={len(sp_pairs)}")
qks_with_0 = [m for m, _ in qks if m & 1]
qks_no_k = [m for m, _ in qks if (m & kmask) == 0]
print(f"  QKs containing 0: {[ [u for u in range(n) if m&(1<<u)] for m in qks_with_0 ]}")
print(f"  QKs disjoint from K: {len(qks_no_k)}")

# Check if D14 satisfies JSS explicitly!
# Consider the 21 QKs: for each i in {0..6} (vertex 7+i in P7):
#   Q_a(i) = {2, 3, 4, 7+i}, Q_b(i) = {1, 3, 5, 7+i}, Q_c(i) = {1, 2, 6, 7+i}
# Wait: check if {2, 3, 4, 7+i} is a QK!
qk_set = {m: c for m, c in qks}
cyc_qks = []
for i in range(7):
    for base in ([2, 3, 4], [1, 3, 5], [1, 2, 6]):
        m = sum(1 << u for u in base) | (1 << (7 + i))
        if m in qk_set:
            cyc_qks.append((m, qk_set[m]))
print(f"  Valid cyclic QKs {{k_a, k_b, a_c, p_i}}: {len(cyc_qks)}/21")
#Wait: in {2,3,4,7+i}, Pr[1 in Q]=2/3 > 1/2! Instead use {3,4,7+i}, {1,5,7+i}, {2,6,7+i}!
small_qks = []
for i in range(7):
    for base in ([3, 4], [1, 5], [2, 6]):
        m = sum(1 << u for u in base) | (1 << (7 + i))
        if m in qk_set:
            small_qks.append((m, qk_set[m]))
print(f"  Valid small QKs {{k_a, a_b, p_i}}: {len(small_qks)}/21")
if len(small_qks) == 21:
    # Check uniform distribution over these 21 QKs!
    p_in = [Fraction(0)] * n
    p_cov = [Fraction(0)] * n
    for m, c in small_qks:
        for u in range(n):
            if m & (1 << u): p_in[u] += Fraction(1, 21)
            if c & (1 << u): p_cov[u] += Fraction(1, 21)
    ok = all(p_in[u] <= Fraction(1, 2) and p_cov[u] >= Fraction(1, 2) for u in range(n))
    print(f"  Uniform over 21 small QKs satisfies JSS? {ok}")
    print(f"    max Pr[v in Q] = {max(p_in)}, min Pr[v in N^+[Q]] = {min(p_cov)}")
    print(f"    p_in  = {p_in}")
    print(f"    p_cov = {p_cov}")

# Now test ORIENTED |K|=4 Strong P CE!
# Replace digons 1<->4, 2<->5, 3<->6 with 3-cycles or use Lane 200's n=12 oriented gadget!
# Actually, in an oriented digraph, how do we make K={0,1,2,3} an out-kernel with NO QK avoiding K
# and NO QK != K containing 0?
# Look at {1, 2, 3} with A_1={4}, A_2={5}, A_3={6}, 4->5->6->4:
# Instead of 1<->4, put 1->5 (wait: 1->5->6->4->1 is oriented!)
# Check: 1->5, 2->6, 3->4, and 4->1, 5->2, 6->3, and 4->5->6->4, and {4,5,6}->0, and 0->P7!
# WAIT A SECOND! Is that ALREADY ORIENTED on 14 vertices?!
def build_d14_oriented():
    n = 14
    adj = [0] * n
    for j in range(7, 14):
        adj[0] |= (1 << j)
    # Oriented arcs between {1,2,3} and {4,5,6}:
    # 1->5, 2->6, 3->4 (so K={0,1,2,3} is an out-kernel!)
    adj[1] |= (1 << 5)
    adj[2] |= (1 << 6)
    adj[3] |= (1 << 4)
    # 4->1, 5->2, 6->3 (so A_1={4}, A_2={5}, A_3={6}, no digons!)
    adj[4] |= (1 << 1)
    adj[5] |= (1 << 2)
    adj[6] |= (1 << 3)
    # pure C3: 4->5->6->4
    adj[4] |= (1 << 5)
    adj[5] |= (1 << 6)
    adj[6] |= (1 << 4)
    # {4,5,6} -> 0
    adj[4] |= (1 << 0)
    adj[5] |= (1 << 0)
    adj[6] |= (1 << 0)
    # P7 on 7..13
    for i in range(7):
        for d in (1, 2, 4):
            j = (i + d) % 7
            adj[7 + i] |= (1 << (7 + j))
    return n, adj, 0b1111

no, adjo, kmasko = build_d14_oriented()
oriented = all(not ((adjo[u]&(1<<v)) and (adjo[v]&(1<<u))) for u in range(no) for v in range(u+1, no))
sfo = is_source_free(no, adjo)
irredo = is_irredundant_kernel(no, adjo, kmasko)
qkso = get_qks(no, adjo)
fullo = (1 << no) - 1
sp_pairso = []
for i in range(len(qkso)):
    m1, c1 = qkso[i]
    for j in range(i + 1, len(qkso)):
        m2, c2 = qkso[j]
        if (m1 & m2) == 0 and (c1 | c2) == fullo:
            sp_pairso.append((m1, m2))
print(f"\nD14_oriented (|K|=4): n={no}, oriented={oriented}, source_free={sfo}, irred_kernel={irredo}, |QKs|={len(qkso)}, SP_pairs={len(sp_pairso)}")
print(f"  QKs containing 0: {[ [u for u in range(no) if m&(1<<u)] for m, _ in qkso if m & 1 ]}")
print(f"  QKs disjoint from K: {sum(1 for m, _ in qkso if (m & kmasko) == 0)}")
