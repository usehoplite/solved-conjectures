from fractions import Fraction
from audit_l259 import bits, is_oriented, is_sc, alpha_le_2, n_plus_closed, n_pp_closed, all_is, all_qks

# 13 vertices:
# 0 = u* (w=0)
# 1,2,3 = B (C3: 1->2->3->1), w = 3/17 each (total 9/17), N_Gbar(0) = {1,2,3}
# 4 = m* (w=0), 5 = m0 (w=3/17), 4->5, {4,5} non-adj to B={1,2,3}, {4,5} -> 0
# 6,7,8,9,10 = T5 (regular 5-tournament: i -> i+1, i+2 mod 5), w = 1/17 each (total 5/17)
#   1 -> T5 (so deg^-_B(t)=1, deg^+_B(t)=0!), {2,3} non-adj to T5, T5 -> 0
#   T5 -> 4 (m*), 5 (m0) -> T5 (so no t in T5 covers m0, and m* does not cover T5!)
# 11 = S (w=0): 0 -> 11, 11 -> {1,2,3,12}, {4,5,6..10} -> 11
# 12 = relay (w=0): 0 -> 12, 11 -> 12, {1,2,3} -> 12, 12 -> {4,5,6..10}

n = 13
adj = [0] * n

# 0 -> 11, 12 (and N_Gbar(0) = {1,2,3}, {4..10} -> 0)
adj[0] |= (1 << 11) | (1 << 12)
for v in range(4, 11):
    adj[v] |= (1 << 0)

# B = {1,2,3} C3
adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
# B -> 12
for b in [1, 2, 3]: adj[b] |= (1 << 12)
# 1 -> T5
for t in range(6, 11): adj[1] |= (1 << t)

# M0 = {4,5}: 4 -> 5, 5 -> T5, T5 -> 4
adj[4] |= (1 << 5)
for t in range(6, 11):
    adj[5] |= (1 << t)
    adj[t] |= (1 << 4)

# T5 = {6,7,8,9,10}: i -> i+1, i+2 mod 5
for i in range(5):
    u = 6 + i
    adj[u] |= (1 << (6 + (i + 1) % 5)) | (1 << (6 + (i + 2) % 5))

# 11 -> {1,2,3,12}, {4..10} -> 11
adj[11] |= (1 << 1) | (1 << 2) | (1 << 3) | (1 << 12)
for v in range(4, 11): adj[v] |= (1 << 11)

# 12 -> {4..10}
for v in range(4, 11): adj[12] |= (1 << v)

print(f"oriented={is_oriented(adj)}, SC={is_sc(adj)}, alpha<=2={alpha_le_2(adj)}")
# Check if any triangle in Gbar
if not alpha_le_2(adj):
    for a in range(n):
        for b in range(a+1, n):
            for c in range(b+1, n):
                if not (((adj[a]>>b)&1) or ((adj[b]>>a)&1) or ((adj[a]>>c)&1) or ((adj[c]>>a)&1) or ((adj[b]>>c)&1) or ((adj[c]>>b)&1)):
                    print("  IS of size 3:", (a, b, c))
                    break

# Weights: perturb slightly so S=(11,) is UNIQUE IS-maximizer!
# Try beta = 9/17 + eps, or integer weights: B=[31,31,31], m0=30, T5=[10,10,10,10,10] (total = 93 + 30 + 50 = 173)
w_int = [0, 31, 31, 31, 0, 30, 10, 10, 10, 10, 10, 0, 0]
tot = sum(w_int)
w = [Fraction(x, tot) for x in w_int]
iss = all_is(adj)
qks = set(all_qks(adj))
best = max(sum(w[v] for v in bits(n_plus_closed(adj, S), n)) for S in iss)
max_iss = [S for S in iss if sum(w[v] for v in bits(n_plus_closed(adj, S), n)) == best]
print(f"w_int={w_int}, tot={tot}, max_IS_cov={best} ({float(best):.6f}), maximizers={max_iss}")
S = (11,)
U = [v for v in range(n) if not ((n_pp_closed(adj, S) >> v) & 1)]
M = [v for v in range(n) if ((n_pp_closed(adj, S) >> v) & 1) and not ((n_plus_closed(adj, S) >> v) & 1)]
M_minus = [v for v in M if (adj[v] >> 0) & 1]
B_mask = 0b1110
M0_deg_in_0 = [m for m in M_minus if not any((adj[b] >> m) & 1 for b in [1,2,3])]
M0_deg_out_0 = [m for m in M_minus if (adj[m] & B_mask) == 0]
print(f"U={U}, M^-={M_minus}")
print(f"M^-_0 (deg^-_B=0) = {M0_deg_in_0}, has out-dom = {any(((1<<m)|(adj[m]&sum(1<<x for x in M0_deg_in_0))) == sum(1<<x for x in M0_deg_in_0) for m in M0_deg_in_0)}")
print(f"M^-_0 (deg^+_B=0) = {M0_deg_out_0}, has out-dom = {any(((1<<m)|(adj[m]&sum(1<<x for x in M0_deg_out_0))) == sum(1<<x for x in M0_deg_out_0) for m in M0_deg_out_0)}")

covs = []
for b in [1, 2, 3]:
    p = (0, b)
    c = sum(w[v] for v in bits(n_plus_closed(adj, p), n))
    covs.append(c)
    print(f"  P={p}: is_QK={p in qks}, cov={c} ({float(c):.6f})")
avg = sum(covs) / 3
print(f"  3-pair AVERAGE = {avg} ({float(avg):.6f})  {'< 1/2 !!!' if avg < Fraction(1,2) else '>= 1/2'}")
print(f"  3-pair MAX     = {max(covs)} ({float(max(covs)):.6f})")
