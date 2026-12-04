from fractions import Fraction
from probe_v1d_fsqk import exact_v1d_fsqk, is_unblocked, is_lik_covered, is_source_free, all_qks

# Construct the exact obstruction graph:
# t = 0
# U^- = {a=1} with a -> t (1 -> 0)
# U^+ = {c=2} with t -> c (0 -> 2)
# U^0 = C3 or T5 on {3, 4, 5} (say C3: 3->4->5->3)
# Arcs: U^0 -> a (3,4,5 -> 1), c -> U^0 (2 -> 3,4,5), and c -> a (2 -> 1) so t->c->a makes t unblocked!
# Also need a unblocked (1 -> 2? Wait: if 1->2, then a->c->U^0 makes U^0 in N^{++}[a]!)
# Also need c unblocked (N^-(c) = {0, 1}; c->a->t puts 0 in N^{++}[c]!)
# Also need U^0 unblocked (N^-(3) = {5, 2}; 3->1->2 puts 2 in N^{++}[3]!)
# Now attach I = {q_a=6, q_c=7, q_3=8, q_4=9, q_5=10} with 1->6, 2->7, 3->8, 4->9, 5->10
# Wait: to make q_i unblocked, add back-arcs from q_i! E.g. q_a -> 3,4,5? (since 3->1->q_a? Wait: 6->3->1 makes 1 in N^{++}[6]!)
# Let's test this 11-vertex graph!
n = 11
out = [0] * n
def add(u, v): out[u] |= (1 << v)

# t=0, a=1, c=2, U0={3,4,5}, I={6,7,8,9,10}
add(1, 0) # a -> t
add(0, 2) # t -> c
add(2, 1) # c -> a (so t->c->a? Wait: to make t unblocked we need a in N^{++}[t], so t->c->a works!)
# C3 on {3,4,5}
add(3, 4); add(4, 5); add(5, 3)
# U0 -> a, c -> U0
for u in [3, 4, 5]:
    add(u, 1)
    add(2, u)
# To make a unblocked (N^-(a) = {2, 3, 4, 5}): a -> t -> c gives 2 in N^{++}[a]; what about 3,4,5?
# If a -> 3? No, we want U0 -> a. Put a -> 6 (q_a) and 6 -> 3,4,5 (so a -> 6 -> 3,4,5 makes a unblocked!!)!
add(1, 6)
for u in [3, 4, 5]: add(6, u)
# Make 6 unblocked: N^-(6) = {1}; 6 -> 3 -> 1 puts 1 in N^{++}[6]!
# Now attach q_c=7, q_3=8, q_4=9, q_5=10:
add(2, 7); add(7, 0) # 7 -> 0 -> 2 makes 7 unblocked!
add(3, 8); add(8, 5) # 8 -> 5 -> 3 makes 8 unblocked!
add(4, 9); add(9, 3) # 9 -> 3 -> 4 makes 9 unblocked!
add(5, 10); add(10, 4) # 10 -> 4 -> 5 makes 10 unblocked!
# Check unblockedness of 0, 5, 3, 4:
# N^-(0) = {1, 7}: 0->2->1 and 0->2->7! Both in N^{++}[0]!
# N^-(5) = {4, 2, 6, 8}: 5->3->4, 5->1->6, 5->1->0->2 (dist 3! add 10->2? No, 5->10->2 puts 2 in N^{++}[5]!)
for q in [8, 9, 10]: add(q, 2)
# Check N^-(2) = {0, 8, 9, 10}: 2->3->8, 2->4->9, 2->5->10, 2->1->0! ALL in N^{++}[2]!
# Check N^-(3) = {5, 2, 6, 9}: 3->4->5, 3->8->2, 3->1->6, 3->4->9! ALL in N^{++}[3]!
# Check N^-(4) = {3, 2, 6, 10}: 4->5->3, 4->9->2, 4->1->6, 4->5->10! ALL in N^{++}[4]!
# Check N^-(5) = {4, 2, 6, 8}: 5->3->4, 5->10->2, 5->1->6, 5->3->8! ALL in N^{++}[5]!

print("sf:", is_source_free(n, out), "unblocked:", is_unblocked(n, out))
# Check our specific weight w on I = {6, 7, 8, 9, 10}: w(6)=10, w(7)=9, w(8)=w(9)=w(10)=100
w = [0] * n
w[6] = 10; w[7] = 9; w[8] = 100; w[9] = 100; w[10] = 100
qks = all_qks(n, out)
v1d = [q for (q, n1) in qks if (n1 >> 0) & 1]
best_q = min(v1d, key=lambda q: sum(w[v] for v in range(n) if (q >> v) & 1))
best_w = sum(w[v] for v in range(n) if (best_q >> v) & 1)
print(f"Total w={sum(w)}, half={sum(w)/2}, best V1D-QK weight={best_w}, best_q={[v for v in range(n) if (best_q>>v)&1]}")
# Also check exact val_V1D_FSQK(t=0)
print("Exact val_V1D_FSQK(t=0) =", exact_v1d_fsqk(n, out, 0))
