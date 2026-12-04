from fractions import Fraction

# 1. Verify 8-vertex Subcase 2B gadget
# Vertices: 0=s, 1=a1, 2=a2, 3=a3, 4=b1, 5=b2, 6=b3, 7=z
n = 8
adj = [0] * n
def add(u, v):
    adj[u] |= (1 << v)

# s -> a1, a2, a3; z -> s
for a in [1, 2, 3]: add(0, a)
add(7, 0)
# a1 -> a2 -> a3 -> a1
add(1, 2); add(2, 3); add(3, 1)
# ai -> bi, bi -> aj (j != i)
add(1, 4); add(2, 5); add(3, 6)
add(4, 2); add(4, 3)
add(5, 3); add(5, 1)
add(6, 1); add(6, 2)
# b1 -> b2 -> b3 -> b1
add(4, 5); add(5, 6); add(6, 4)
# bi -> z and bi -> s
for b in [4, 5, 6]:
    add(b, 7)
    add(b, 0)

def n1(S):
    r = S
    for i in range(n):
        if (S >> i) & 1: r |= adj[i]
    return r

def n2(S):
    return n1(n1(S))

def is_indep(S):
    for i in range(n):
        if (S >> i) & 1:
            if adj[i] & S: return False
    return True

# Check alpha(D)
max_is = 0
for S in range(1, 1 << n):
    if is_indep(S):
        max_is = max(max_is, bin(S).count('1'))
print(f"8-vertex gadget: alpha(D) = {max_is}")
# Check strongly connected
sc = True
for u in range(n):
    vis = 1 << u
    for _ in range(n):
        vis = n1(vis)
    if vis != (1 << n) - 1: sc = False
print(f"Strongly connected: {sc}")

# Check S = {0} (s), w = [0, 1/3, 1/3, 1/3, 0, 0, 0, 0]
w = [Fraction(0), Fraction(1,3), Fraction(1,3), Fraction(1,3), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
A = n1(1 << 0)
Z = ((1 << n) - 1) & ~n2(1 << 0)
print(f"S={{s}}: A={bin(A)}, Z={bin(Z)} (z=7)")
# Check {z, a} for a in A0 = {1,2,3}
for a in [1, 2, 3]:
    Q = (1 << 7) | (1 << a)
    print(f"  {{z, a{a}}}: indep={is_indep(Q)}, is_QK={n2(Q)==(1<<n)-1}, miss={[i for i in range(n) if not ((n2(Q)>>i)&1)]}")

# List all QKs of 8v gadget and their weights
qks = [S for S in range(1, 1 << n) if is_indep(S) and n2(S) == (1 << n) - 1]
print(f"All QKs ({len(qks)}):")
for q in qks:
    verts = [i for i in range(n) if (q >> i) & 1]
    cov = sum(w[i] for i in range(n) if (n1(q) >> i) & 1)
    print(f"  Q={verts}, w(N^+[Q])={cov}")

# 2. Check M-Completion and D-pruned M-Completion on T32[12 <- H] and (T32[12 <- H])^+
# Note: in (T32[12 <- H])^+, for any Q_H in M-Completion(H) with seed u in H:
# Let's verify our exact theorem: if M-Completion(H) != empty, then for any u in H and Q_M in Q(H[M_H(u)])
# with {u} U Q_M in Q(H), in D^+ = (T32[12 <- H])^+:
# M_{D^+}(u) = M_H(u) U {q_v : v in supp(w), v != u}.
# Every q_v (v in T32 \ {12}) has NO in-neighbors in M_{D^+}(u) if v in N^+_{T32}(12) U N^-_{T32}(12) = T32 \ {12},
# because ALL of T32 \ {12} is adjacent to u! So ALL q_v (v in T32 \ {12}) are isolated in M_{D^+}(u)!
# Thus Q_M' = Q_M U {q_v : v in supp(w), v != u, v not in N^+_H[Q_M]} is a QK of D^+[M_{D^+}(u)]!
# After D-pruning {u} U Q_M' in D^+, every q_v with v in N^+_{D}[{u} U Q_M] is pruned!
# So the pruned QK has Q0-weight = 1 - w(N^+_D[{u} U Q_M]) <= 1 - 235/442 = 207/442 < 1/2!
print("\nExact T32[12 <- H] bound:")
w_out_12 = Fraction(149, 221) - Fraction(63, 442)
print(f"  w32(N^+[12] \\ {{12}}) = {w_out_12} = {float(w_out_12):.6f} > 1/2")
print(f"  1 - w32(N^+[12] \\ {{12}}) = {1 - w_out_12} = {float(1 - w_out_12):.6f} < 1/2")
