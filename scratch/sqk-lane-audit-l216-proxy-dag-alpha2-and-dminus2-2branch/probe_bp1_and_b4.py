import itertools
import random
from fractions import Fraction

def compute_U(n, adj):
    U = []
    for v in range(n):
        r = (1 << v) | adj[v]
        for w in range(n):
            if (adj[v] >> w) & 1:
                r |= adj[w]
        U.append([u for u in range(n) if not ((r >> u) & 1)])
    return U

def is_source_free(n, adj):
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True

def alpha_le_2(n, adj):
    for a, b, c in itertools.combinations(range(n), 3):
        ab = ((adj[a] >> b) & 1) or ((adj[b] >> a) & 1)
        ac = ((adj[a] >> c) & 1) or ((adj[c] >> a) & 1)
        bc = ((adj[b] >> c) & 1) or ((adj[c] >> b) & 1)
        if not (ab or ac or bc):
            return False
    return True

def all_qks(n, adj, U):
    qks = []
    for v in range(n):
        if not U[v]:
            qks.append((v,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if not (set(U[u]) & set(U[v])):
                qks.append((u, v))
    return qks

# 1. Test: Can b0 => b1 => z (z in K) occur with k in K, b0 -> k -> z, k not~ b1, alpha<=2, SF?
print("=== 1. Testing b0 => b1 => z with k in K, b0 -> k -> z, k not~ b1 ===")
# Let n = 5: 0=b0, 1=b1, 2=z (king), 3=k (king), 4=extra (to ensure b0, b1 in B)
# Actually n = 4? 0=b0, 1=b1, 2=z, 3=k.
# Required:
# 1->0 (0 not-> 1, no 0->w->1)
# 2->1 (1 not-> 2, no 1->w->2)
# 0->3, 3->2, 3 not~ 1
# 2 in K, 3 in K; 0,1 in B; alpha<=2; SF.
# Since 3 not~ 1, every other vertex (0, 2) must be adj to 1 or 3 (already 1->0, 0->3, 2->1, 3->2!).
# Check U(0): 0->3->2, so 0 reaches {0, 3, 2}; misses 1! So U(0)={1}.
# Check U(1): 1->0->3, so 1 reaches {1, 0, 3}; misses 2! So U(1)={2}.
# Check U(2): need 2 to 2-reach {0, 1, 2, 3}. 2->1->0, so 2 reaches {2,1,0}; need 2->3 or 2->0->3!
# Since 2->0->3 doesn't violate anything? Wait: 2->0->3 makes 2 a king!
# Check 2->0: does 2->0 violate 1=>2? No, 1->0 not 0->2. Does 2->0 violate 0=>1? No, 0 not->2.
# Check U(3): 3->2->1, so 3 reaches {3,2,1}; need 3 to 2-reach 0! We have 3->2->0! So 3 IS A KING!
# Check SF: 1->0, 2->1, 3->2, 0->3. Every vertex has in-degree >= 1!
adj = [0]*4
edges = [(1,0), (2,1), (0,3), (3,2), (2,0)]
for u, v in edges:
    adj[u] |= 1 << v
U = compute_U(4, adj)
print(f"n=4 witness edges={edges}:")
print(f"  SF={is_source_free(4, adj)}, alpha<=2={alpha_le_2(4, adj)}")
print(f"  U={U}, K={[v for v in range(4) if not U[v]]}, B={[v for v in range(4) if U[v]]}")
gp = {v: [z for z in U[v] if (adj[z] >> v) & 1] for v in range(4) if U[v]}
print(f"  G_proxy={gp}")
print(f"  Notice: 0 => 1 => 2 (king), K_P={{3}} subset N[0], 3 -> 2 (so 3 in N^-[2]), YET 3 NOT-> 0 (0 -> 3) because 3 not~ 1!")
print(f"  AND notice: {{0, 2}} is NOT independent (2->0), {{3, 1}} IS a QK covering 0 and 3!")

# 2. Test: Can C4 + u in B (|B|=5, |K|=2, n=7) occur where C4 has NO path to K in G_proxy and {0,2} not a QK?
print("\n=== 2. Testing C4 + u in B (|B|=5, |K|=2, n=7) ===")
# Random/targeted search for n=7: C4 = {0,1,2,3}, u = 4, K = {5, 6}
# 1->0, 2->1, 3->2, 0->3; 4 in U(0) cap U(2); 4->0, 4->3 (so 0=>4);
# Need 5->4 (so 4 SF), 0->6->5 (so 5 not in U(0) even if 5->0!), and 5->0, 5->2?
# Wait: if 0->6 and 6->5, can 6 be a king without breaking 0=>1, 0 not->4?
# 6 must NOT->1 (else 0->6->1) and 6 must NOT->4 (else 0->6->4)!
# Let's test! Put 0->6, 6->5, 5->4, 5->0, 5->2, 4->0, 4->3, 6->2, 6->3, 5->6, 6->0, 2->6?
rng = random.Random(42)
found_c4_u = 0
for trial in range(50000):
    adj = [0]*7
    # C4
    adj[1] |= 1<<0; adj[2] |= 1<<1; adj[3] |= 1<<2; adj[0] |= 1<<3
    # 4->0, 4->3 (no arcs from C4 to 4)
    adj[4] |= (1<<0) | (1<<3)
    if rng.random() < 0.5: adj[4] |= 1<<1
    if rng.random() < 0.5: adj[4] |= 1<<2
    # 5->4 so 4 SF
    adj[5] |= 1<<4
    # Random edges involving 5, 6 respecting 4 in U(0) cap U(2) and C4 proxy
    # 0 not->5, 2 not->5 (since 5->4)
    for u in range(7):
        for v in [5, 6]:
            if u == v: continue
            if v == 5 and u in (0, 2): continue
            if rng.random() < 0.5: adj[u] |= 1<<v
        for v in range(5):
            if u in (5, 6):
                if u == 5 and v == 4: continue
                if rng.random() < 0.5: adj[u] |= 1<<v
    # Quick check C4 proxy
    ok = True
    for i in range(4):
        j = (i+1)%4
        if any(((adj[i]>>w)&1) and ((adj[w]>>j)&1) for w in range(7)):
            ok = False; break
    if not ok: continue
    if not is_source_free(7, adj): continue
    if not alpha_le_2(7, adj): continue
    U = compute_U(7, adj)
    K = [v for v in range(7) if not U[v]]
    B = [v for v in range(7) if U[v]]
    if set(B) != {0,1,2,3,4}: continue
    if 4 not in U[0] or 4 not in U[2]: continue
    gp = {v: [z for z in U[v] if (adj[z] >> v) & 1] for v in B}
    # Check if C4 reaches K in G_proxy
    vis = {0,1,2,3}
    stack = [0,1,2,3]
    reaches_K = False
    while stack:
        cur = stack.pop()
        for nxt in gp.get(cur, []):
            if nxt in K:
                reaches_K = True
            elif nxt not in vis:
                vis.add(nxt)
                stack.append(nxt)
    if not reaches_K:
        found_c4_u += 1
        if found_c4_u <= 2:
            print(f"FOUND n=7 C4+u NO-PATH-TO-K witness #{found_c4_u}!")
            print("  adj:", {v: [w for w in range(7) if (adj[v]>>w)&1] for v in range(7)})
            print("  U:", {v: U[v] for v in range(7)})
            print("  G_proxy:", gp)
            print("  QKs:", all_qks(7, adj, U))
print(f"Total n=7 C4+u no-path-to-K witnesses in 50k trials: {found_c4_u}")
