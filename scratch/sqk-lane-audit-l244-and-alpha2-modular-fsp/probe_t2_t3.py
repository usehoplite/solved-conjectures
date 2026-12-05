import random
from fractions import Fraction
from probe_fsp_alpha2 import exact_simplex_max_t, all_indep_qks

def check_fsp_star(n, adj):
    """Check FSP*: max t s.t. 2*Pr[v in N^+(Q)] + Pr[v in Q] >= 2t and E[|Q|] <= n/2."""
    qks = all_indep_qks(n, adj)
    if not qks:
        return None
    # For FSP*, row v has coefficient 1 if v in Q, 2 if v in N^+(Q), 0 otherwise.
    # We want sum_j A[v][j] x_j >= 1 (i.e. t_star >= 1).
    A_rows = []
    for v in range(n):
        row = []
        for (m, r1) in qks:
            if (m >> v) & 1:
                row.append(1)
            elif (r1 >> v) & 1:
                row.append(2)
            else:
                row.append(0)
        A_rows.append(row)
    cost_row = [m.bit_count() for (m, _) in qks]
    t_star, x_star = exact_simplex_max_t(A_rows, cost_row, Fraction(n, 2))
    return t_star

def check_unconstrained_half_cov(n, adj):
    """Check max t s.t. Pr[v in N^+[Q]] >= t (NO size constraint)."""
    qks = all_indep_qks(n, adj)
    A_rows = [[1 if ((r1 >> v) & 1) else 0 for (_, r1) in qks] for v in range(n)]
    t_star, _ = exact_simplex_max_t(A_rows, [0]*len(qks), None)
    return t_star

random.seed(250)

# 1. Test unconstrained half-coverage on 200 arbitrary random digraphs (incl sparse, alpha >= 3, sources, sinks)
min_unc = Fraction(1)
for trial in range(200):
    n = random.randint(4, 9)
    p = random.uniform(0.1, 0.4)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                adj[u].add(v)
    t = check_unconstrained_half_cov(n, adj)
    if t < min_unc:
        min_unc = t
        if t < Fraction(1, 2):
            print("FOUND < 1/2 UNCONSTRAINED!", n, t, adj)
print(f"[1] 200 arbitrary digraphs unconstrained half-cov: min t* = {min_unc}")

# 2. Test FSP* (2*p_v + q_v >= 1) on 100 SF alpha<=2 digraphs (n=4..10)
from probe_fsp_alpha2 import gen_alpha2_sf
min_star = Fraction(2)
cnt = 0
tries = 0
while cnt < 100 and tries < 3000:
    tries += 1
    n = random.randint(4, 10)
    adj = gen_alpha2_sf(n, cnt % 3)
    if adj is None:
        continue
    t = check_fsp_star(n, adj)
    if t < min_star:
        min_star = t
    cnt += 1
print(f"[2] {cnt}/100 alpha<=2 SF digraphs FSP* (2p_v + q_v >= 1): min = {min_star}")

# 3. Check if FSP* can EVER fail on a general SF digraph (150 random SF digraphs n=4..9)
min_star_gen = Fraction(2)
cnt_g = 0
tries = 0
while cnt_g < 150 and tries < 3000:
    tries += 1
    n = random.randint(4, 9)
    p = random.uniform(0.15, 0.45)
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and random.random() < p:
                adj[u].add(v)
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]: radj[v].add(u)
    if any(len(radj[u]) == 0 for u in range(n)):
        continue
    t = check_fsp_star(n, adj)
    if t < min_star_gen:
        min_star_gen = t
        if t < 1:
            print("FSP* FAIL on general SF:", n, t, adj)
    cnt_g += 1
print(f"[3] {cnt_g}/150 general SF digraphs FSP* (2p_v + q_v >= 1): min = {min_star_gen}")
