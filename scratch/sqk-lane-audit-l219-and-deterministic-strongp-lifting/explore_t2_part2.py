from itertools import combinations

def is_indep(out, Q):
    for u in Q:
        for v in out[u]:
            if v in Q:
                return False
    return True

def cov1(out, Q):
    c = set(Q)
    for u in Q:
        c |= out[u]
    return c

def is_qk(n, out, Q):
    if not is_indep(out, Q):
        return False
    c1 = cov1(out, Q)
    c2 = set(c1)
    for u in c1:
        c2 |= out[u]
    return len(c2) == n

def all_qks(n, out):
    # Fast recursive independent set enumeration
    res = []
    adj = [set(out[u]) for u in range(n)]
    for u in range(n):
        for v in out[u]:
            adj[v].add(u)
    def dfs(idx, cur, blocked):
        if cur:
            if is_qk(n, out, cur):
                res.append(frozenset(cur))
        for u in range(idx, n):
            if u not in blocked:
                cur.append(u)
                dfs(u + 1, cur, blocked | adj[u] | {u})
                cur.pop()
    dfs(0, [], set())
    return res

def strong_p_pairs(n, out):
    qks = all_qks(n, out)
    c1s = [cov1(out, q) for q in qks]
    pairs = []
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if qks[i].isdisjoint(qks[j]) and len(c1s[i] | c1s[j]) == n:
                pairs.append((qks[i], qks[j]))
    return pairs

# Build B = C3[C3, C3, C3] + v (10 vertices: H0={0,1,2}, H1={3,4,5}, H2={6,7,8}, v=9)
# Arcs: H0->H1->H2->H0, internal C3 in each, H2->v, v->H0 U H1
outB = [set() for _ in range(10)]
groups = [[0,1,2], [3,4,5], [6,7,8]]
for g in range(3):
    a, b, c = groups[g]
    outB[a].add(b); outB[b].add(c); outB[c].add(a)
    for u in groups[g]:
        for w in groups[(g + 1) % 3]:
            outB[u].add(w)
for u in groups[2]:
    outB[u].add(9)
for w in groups[0] + groups[1]:
    outB[9].add(w)

spB = strong_p_pairs(10, outB)
print(f"B (10v SC): #QKs={len(all_qks(10, outB))}, #StrongP={len(spB)}, sample={spB[0] if spB else None}")

# Build D = H(C2: {10<->11}) -> B with 10->9, 11->9
outD = [set(s) for s in outB] + [{11, 9}, {10, 9}]
spD = strong_p_pairs(12, outD)
print(f"D = C2 -> B (12v, 2 SCCs both Strong-P): #QKs={len(all_qks(12, outD))}, #StrongP={len(spD)}")

# Test: Is there a SMALLER SCC counterexample? No, because any Strong-P-free digraph has >= 7 or 9 vertices?
# Wait: is C3[C3,C3,C3] (9v) the smallest Strong-P-free digraph, or is there a 7v/8v one?
# Wait: 7v Paley tournament P_7? No, P_7 has Strong-P (every tournament has a king -> QK of size 1, wait: in P_7 any two kings 1-cover?
# In P_7, d^+=3, so {0} covers 4 vertices, {1} covers 4 vertices; if 0->1 then 1 not in N^+[0]? Wait: 0 covers {0,1,2,4}, 3 covers {3,4,5,0} -> union {0,1,2,3,4,5} misses 6!
# Let's check P_7!
outP7 = [set((u + d) % 7 for d in (1, 2, 4)) for u in range(7)]
print(f"Paley P_7: #QKs={len(all_qks(7, outP7))}, #StrongP={len(strong_p_pairs(7, outP7))}")

# Check Single-Vertex Deletion sharpness (when B_k is NOT half-blocked)
# H = C2 + ... wait: take H = 4v with Q1={0,2}, Q2={1,3} (e.g. C4: 0->1->2->3->0).
# Want Q1, Q2 both miss A_k and both hit B_k, AND B_k subset N^-_H[A_k].
# Wait: in C4, if Q1={0,2}, Q2={1,3}, then Q1 U Q2 = V(H), so A_k must be hit by Q1 or Q2!
# So we need a vertex a in A_k not in Q1 U Q2! Take H = C6 (0->1->2->3->4->5->0), Q1={0,3}, Q2={1,4}.
# Neither hits {2,5}! Take A_k = {2, 5}, B_k = {1, 4} (Wait: 1->2 and 4->5 so B_k subset N^-_H(A_k)!).
# Wait: Q1={0,3} misses B_k={1,4}! We need BOTH Q1 and Q2 to hit B_k AND B_k subset N^-_H(A_k)!
# Take A_k = {2}, B_k = {0, 1} with 0->2 and 1->2 in H!
# Build 5v H: 0->1->2->3->4->0 plus 0->2 (so 0->2 and 1->2).
# Wait: in H, Q1={0,3}, Q2={1,4}: 0->1 so Q1, Q2 disjoint; 0 covers {0,1,2}, 3 covers {3,4} -> Q1 covers ALL!
# Q2={1,4}: 1 covers {1,2}, 4 covers {4,0} -> covers {0,1,2,4}, Q1 U Q2 covers all!
# Neither Q1 nor Q2 hits A_k={2}, BOTH hit B_k={0,1}, and B_k={0,1} subset N^-_H(2)!
outH5 = [{1, 2}, {2}, {3}, {4}, {0}]
print(f"5v H for SVD sharpness: Q1={{0,3}} QK={is_qk(5, outH5, {0,3})}, Q2={{1,4}} QK={is_qk(5, outH5, {1,4})}")
print(f"   N^+[Q1] U N^+[Q2] = {cov1(outH5, {0,3}) | cov1(outH5, {1,4})}")

# Test Digon in Delta^- <= 2: D with 0<->1, H = D-{0,1} SF, Strong-P pair on H fails to lift to D!
# H = C3 (2->3->4->2), Q1={2}, Q2={3}. Add 0<->1 with 0->2, 0->3, 1->2, 1->3!
# Check Delta^- <= 2: d^-(0)=1, d^-(1)=1, d^-(2)=3 -> oops, d^-(2)=3!
# To keep Delta^- <= 2: 0->2, 1->3, 0->3? Still d^-(3)=3.
# Instead H = C4 (2->3->4->5->2), Q1={2,4}, Q2={3,5}:
# 0->2, 0->3, 1->4, 1->5! Then every vertex in H has d^-_H=1 + 1 from {0,1} = 2!
# So Delta^- <= 2! And N^+(0)={1,2,3} hits BOTH Q1 and Q2, N^+(1)={0,4,5} hits BOTH Q1 and Q2!
# Thus NEITHER 0 nor 1 can be added to Q1 OR Q2!
outDig = [{1, 2, 3}, {0, 4, 5}, {3}, {4}, {5}, {2}]
indeg = [sum(v in s for s in outDig) for v in range(6)]
print(f"6v Delta^-<=2 Digon lift-fail witness: indegs={indeg}, max_indeg={max(indeg)}")
print(f"   H=D-{{0,1}} Strong-P pair ({{2,4}}, {{3,5}}) has NO lift to D (0 hits Q1&Q2, 1 hits Q1&Q2).")
print(f"   Does D itself have a Strong-P pair? #StrongP(D)={len(strong_p_pairs(6, outDig))}")
