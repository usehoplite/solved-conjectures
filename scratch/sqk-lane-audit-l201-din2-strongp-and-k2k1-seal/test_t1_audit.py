import random
from itertools import combinations
from fractions import Fraction

def reach2(n, out, S):
    n1 = set(S)
    for u in S: n1 |= out[u]
    n2 = set(n1)
    for u in n1: n2 |= out[u]
    return n2

def get_kings_and_U(n, out):
    allv = set(range(n))
    U = {}
    K = set()
    for u in range(n):
        U[u] = allv - reach2(n, out, {u})
        if not U[u]:
            K.add(u)
    return K, allv - K, U

def is_alpha_le_2(n, out):
    adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
    for a, b, c in combinations(range(n), 3):
        if b not in adj[a] and c not in adj[a] and c not in adj[b]:
            return False
    return True

def is_semicomplete(B, out):
    for u, v in combinations(B, 2):
        if v not in out[u] and u not in out[v]:
            return False
    return True

def is_source_free(n, out):
    for v in range(n):
        if not any(v in out[u] for u in range(n)):
            return False
    return True

def all_qks(n, out):
    qks = []
    for r in range(1, 3): # alpha <= 2
        for S in combinations(range(n), r):
            if r == 2 and (S[1] in out[S[0]] or S[0] in out[S[1]]):
                continue
            if len(reach2(n, out, S)) == n:
                n1 = set(S)
                for u in S: n1 |= out[u]
                qks.append((frozenset(S), frozenset(n1)))
    return qks

# 1. Construct D6 (Catch #1) and CatchB_8v_exactUb (Catch #2) from first principles
# D6: n=6, SC, oriented, B={0,1,2} C3, v*=3, K={3,4,5}, N^-(v*)={4} non-adj to S={0,1,2}
def make_D6():
    n = 6
    out = {u: set() for u in range(n)}
    # S = {0,1,2} is C3: 0->1->2->0
    out[0].add(1); out[1].add(2); out[2].add(0)
    # v* = 3. N^-(3) = {4}. 3 -> {0,1,2}? Wait: if 3->0,1,2 then 3 is king, 4->3 makes 4 king!
    # Wait: make 3 non-adj to S? No, in D6 4 is non-adj to S, 4->3, 3->5, 5->0,1,2?
    # Let's make: 4->3, 3->5, 5->0,1,2, 0,1,2->5? Wait if 0->5 then 0->5->... not to 3.
    # Make 0,1,2 -> 5? No, then 5->4->3 gives 0->5->4 (dist 2 to 4, dist 3 to 3!).
    # Check: 0->1->2->0, 0,1,2 -> 5, 5 -> 4, 4 -> 3, 3 -> 0,1,2, 3 -> 5, 4 -> 5? No digon:
    # 4->3->0,1,2->5->4, and 3->5? Wait if 3->5 then 4->3->5, 4->3->0,1,2!
    # Check alpha(D6): 4 is non-adj to {0,1,2} (which is C3, so no independent pair in {0,1,2}).
    # 3 is adj to 4,0,1,2,5. 5 is adj to 0,1,2,4,3. So alpha=2!
    out[0].add(5); out[1].add(5); out[2].add(5)
    out[5].add(4)
    out[4].add(3)
    out[3].update([0, 1, 2, 5])
    return n, out

n, out = make_D6()
K, B, U = get_kings_and_U(n, out)
print("D6 check: SF=", is_source_free(n, out), "alpha<=2:", is_alpha_le_2(n, out),
      "K=", sorted(K), "B=", sorted(B), "B_semi:", is_semicomplete(B, out))
for b in sorted(B):
    print(f"  U({b}) = {sorted(U[b])}")
qks = all_qks(n, out)
vstar = 3
S = B
vstar_avoiding_cov_S = [Q for Q, n1 in qks if vstar not in Q and S <= n1]
print("D6 v*-avoiding QKs 1-covering S:", [sorted(Q) for Q in vstar_avoiding_cov_S])
w_out2 = [w for w in K - {vstar} if not any(w in out[b] for b in S)]
print("D6 Outcome II kings (K\\{v*}, no S->w):", sorted(w_out2))

# 2. Test Unconditional Outcome II on 300 random common-v* semicomplete-B digraphs
rng = random.Random(20261205)
tested = 0
out2_holds = 0
out1_holds = 0
for trial in range(5000):
    n = rng.randint(5, 10)
    # Pick B_size in 2..n-2
    s_sz = rng.randint(2, n - 2)
    vstar = n - 1
    out_r = {u: set() for u in range(n)}
    # Make random digraph where S = {0..s_sz-1} has vstar in U(b)
    # Ensure B will be semicomplete by making 0..b_sz-1 semicomplete
    b_sz = rng.randint(s_sz, n - 2)
    for i in range(b_sz):
        for j in range(i+1, b_sz):
            r = rng.random()
            if r < 0.45: out_r[i].add(j)
            elif r < 0.90: out_r[j].add(i)
            else: out_r[i].add(j); out_r[j].add(i)
    # Random arcs among remaining vertices
    for i in range(n):
        for j in range(n):
            if i == j or (i < b_sz and j < b_sz): continue
            if rng.random() < 0.45:
                out_r[i].add(j)
    # Enforce vstar in U(b) for b in 0..s_sz-1:
    # remove b->vstar and for any x->vstar remove b->x
    for b in range(s_sz):
        out_r[b].discard(vstar)
    in_vstar = [x for x in range(n) if vstar in out_r[x]]
    if not in_vstar:
        # add one in-neighbor of vstar not in S
        x = rng.randint(s_sz, n - 2)
        out_r[x].add(vstar)
        in_vstar = [x]
    for b in range(s_sz):
        for x in in_vstar:
            out_r[b].discard(x)
            if x < b_sz:
                out_r[x].add(b) # keep B semicomplete
    if not is_source_free(n, out_r): continue
    K_r, B_r, U_r = get_kings_and_U(n, out_r)
    if not is_semicomplete(B_r, out_r): continue
    S_r = {b for b in B_r if vstar in U_r[b]}
    if not S_r: continue
    tested += 1
    # Check Outcome II (NO alpha<=2 even required!)
    w_list = [w for w in K_r - {vstar} if not any(w in out_r[b] for b in S_r)]
    if w_list:
        out2_holds += 1
    else:
        print("COUNTEREXAMPLE TO UNCONDITIONAL OUTCOME II!!", n, out_r)
        break
print(f"Tested {tested} arbitrary-alpha semicomplete-B common-v* digraphs: Outcome II held in {out2_holds}/{tested}")
