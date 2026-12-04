from fractions import Fraction
from probe_v1d_fsqk import exact_v1d_fsqk, is_unblocked, is_lik_covered, is_source_free

# Test our exact blueprint for a potential V1D-FSQK > 1/2 counterexample on a local-in-king-covered digraph:
# Vertices:
# 0: t (target, blocked!)
# 1: u_t (in C3: 2 -> 3 -> 1 -> 2, and 1 -> 0 so u_t is unique in-neighbor of t)
# 2: a
# 3: s1 (3 -> 1 -> 0, so t in N^{++}[s1])
# 4: s2 (in C3: 4 -> 5 -> 6 -> 4, with 0 -> 4 so t -> s2)
# 5: s2' (5 -> 7 where 7 = q2)
# 6: c
# 7: q2 (sink or back-arc to 6)
# 8: q1 (3 -> 8, sink or back-arc to 2)
# Plus try blocking arcs: u_t -> s2 (1 -> 4), s2' -> u_t (5 -> 1)!
n = 9
out = [0] * n
def add(u, v): out[u] |= (1 << v)

# C3 for u_t: 2 -> 3 -> 1 -> 2
add(2, 3); add(3, 1); add(1, 2)
# u_t -> t
add(1, 0)
# C3 for s2: 4 -> 5 -> 6 -> 4
add(4, 5); add(5, 6); add(6, 4)
# t -> s2
add(0, 4)
# s2' -> q2, s1 -> q1
add(5, 7); add(3, 8)
# blocking arcs: u_t -> s2, s2' -> u_t
add(1, 4); add(5, 1)

print("sf:", is_source_free(n, out), "lik_cov:", is_lik_covered(n, out), "unb:", is_unblocked(n, out))
print("val_V1D_FSQK(t=0) =", exact_v1d_fsqk(n, out, 0))

# Also test variants adding arcs among {0,1,2,3,4,5,6,7,8} while keeping lik_cov
import random
rng = random.Random(99)
best = exact_v1d_fsqk(n, out, 0)
for trial in range(500):
    o2 = list(out)
    for _ in range(rng.randint(1, 5)):
        u, v = rng.randrange(n), rng.randrange(n)
        if u != v and v != 0: # keep N^-(0) = {1}
            o2[u] ^= (1 << v)
    if is_source_free(n, o2) and is_lik_covered(n, o2):
        val = exact_v1d_fsqk(n, o2, 0)
        if val > best:
            best = val
            print("Improved:", val, "unb:", is_unblocked(n, o2), "out:", o2)
print("Best over 500 perturbations:", best)
