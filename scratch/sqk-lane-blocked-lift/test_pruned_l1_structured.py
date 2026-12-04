from fractions import Fraction
from test_pruned_lemma1 import test_pruned_lemma1
from probe_both import test_a5_pruned_exact

def make_circulant_H_plus(m, out_steps, back_steps):
    n = 2 * m
    adj = [0] * n
    for i in range(m):
        for d in out_steps:
            adj[i] |= (1 << ((i + d) % m))
        adj[i] |= (1 << (m + i))
        for d in back_steps:
            # q_{(i+d)%m} -> i
            if d % m != 0:
                adj[m + ((i + d) % m)] |= (1 << i)
    Q_mask = sum(1 << (m + i) for i in range(m))
    w_map = {m + i: Fraction(1, m) for i in range(m)}
    return n, adj, Q_mask, w_map

print("=== C5(1,2)^+ with all circulant back-arc subsets ===")
best_c5 = (Fraction(0), Fraction(0), Fraction(0), None)
for mask in range(1, 16):
    bsteps = [d for d in range(1, 5) if (mask >> (d - 1)) & 1]
    n, adj, Qm, wm = make_circulant_H_plus(5, [1, 2], bsteps)
    bs, bp, ba = test_pruned_lemma1(n, adj, Qm, wm)
    if bs > best_c5[0] or bp > best_c5[1]:
        best_c5 = (bs, bp, ba, bsteps)
    if bs > Fraction(1, 2) or bp > Fraction(1, 2):
        print(f"  C5(1,2)^+ back={bsteps}: strict={bs}, pruned={bp}, any={ba}")
print("Best C5(1,2)^+:", best_c5)

print("\n=== Paley_7^+ with selected circulant back-arc subsets ===")
for bsteps in [[3], [5], [6], [3, 5], [3, 6], [3, 5, 6], [1], [1, 2], [1, 2, 4]]:
    n, adj, Qm, wm = make_circulant_H_plus(7, [1, 2, 4], bsteps)
    bs, bp, ba = test_pruned_lemma1(n, adj, Qm, wm)
    print(f"  Paley_7^+ back={bsteps}: strict={bs}, pruned={bp}, any={ba}")

print("\n=== Test G6_A5-inspired oriented blowups on A5-pruned(opt-IS) ===")
# 1. C3[C3] (9v) + Q (3v, each C3 beats one q_i, cyclic back-arcs q_{(i+1)%3} -> blob_i)
n = 12
adj = [0] * 12
for b in range(3):
    # C3 inside blob b: 3b -> 3b+1 -> 3b+2 -> 3b
    for k in range(3):
        adj[3*b + k] |= (1 << (3*b + (k + 1) % 3))
    # blob b -> blob (b+1)%3
    nb = (b + 1) % 3
    for k in range(3):
        for l in range(3):
            adj[3*b + k] |= (1 << (3*nb + l))
    # blob b -> q_b
    for k in range(3):
        adj[3*b + k] |= (1 << (9 + b))
    # back-arc q_{(b+1)%3} -> blob b
    for k in range(3):
        adj[9 + nb] |= (1 << (3*b + k))
Qm = (1<<9)|(1<<10)|(1<<11)
test_a5_pruned_exact(12, adj, Qm, "C3[C3] + Q3 (full cyclic back)")

# 2. C3 + 3 extra vertices? What about C5(1,2) + Q5 with non-symmetric back-arcs?
# Let's test 2-layer tournament: T = C3 (0,1,2), L1 = (3,4,5) with i -> 3+i, Q = (6,7,8) with 3+i -> 6+i
# plus back-arcs from Q to T!
adj2 = [0] * 9
for i in range(3):
    adj2[i] |= (1 << ((i + 1) % 3))
    adj2[i] |= (1 << (3 + i))
    adj2[3 + i] |= (1 << (6 + i))
    adj2[6 + ((i + 1) % 3)] |= (1 << i)
test_a5_pruned_exact(9, adj2, (1<<6)|(1<<7)|(1<<8), "C3 -> L1 -> Q3 (2-layer)")
