import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact
from test_k2k1_sa_and_bp4_embed import sa_k2k1_star, eval_k2k1_star

# 1. SA on K2+K1 star (tournament minus {(0,1),(0,2)}, 1->2) for n=8 and n=9!
sa_k2k1_star(8, restarts=15, steps=120, seed=808)
sa_k2k1_star(9, restarts=10, steps=100, seed=909)

# 2. Check the exact 12/25 |B_P|=4 obstruction with Family 1 QK (y in N^-(v*) covering B_P, avoiding v*)
adjP = [440, 113, 483, 470, 484, 200, 257, 322, 34]
b_cnt, nP = 4, 9

def eval_with_extra_qk(extra_cov_masks, extra_hits_vstar):
    qks_cov = [(1 << i) | adjP[i] for i in range(nP)] + extra_cov_masks
    hits = [i < b_cnt for i in range(nP)] + extra_hits_vstar
    k = len(qks_cov)
    c = [0]*k + [1]
    A_ub = [[1]*k + [0], [1 if h else 0 for h in hits] + [1]]
    b_ub = [1, 1]
    for v in range(nP):
        row = [0]*k + [1]
        for idx, cov in enumerate(qks_cov):
            if (cov >> v) & 1: row[idx] = -1
        A_ub.append(row); b_ub.append(0)
    st, val, sol = solve_lp_exact(c, A_ub, b_ub)
    return val, sol

t0, _ = eval_with_extra_qk([], [])
print(f"\n|B_P|=4 obstruction baseline restricted LP: t = {t0}")

# Add Family 1: ONE king y in N^-(v*) covering ONLY B_P (mask = 0b1111 = 15), avoiding v*!
t1, sol1 = eval_with_extra_qk([0b1111], [False])
print(f"Adding Family 1 (Q_y covering B_P, avoiding v*): t = {t1}")

# Add Family 2: ONE uncovered witness z_0 in U(0) \ {v*} covering N^+[0] cap P, avoiding v*!
for b in range(4):
    cov_b = (1 << b) | adjP[b]
    tb, _ = eval_with_extra_qk([cov_b], [False])
    print(f"Adding Family 2 (Q_{{z_{b}}} covering N^+[{b}] cap P, avoiding v*): t = {tb}")

# Test if Family 1 (Q_y covering B_P, avoiding v*) ALWAYS lifts ANY |B_P|=4,5,6 restricted LP to >= 1/2!
# Wait: check algebraically! If Q_y covers ONLY B_P and avoids v*, can a tournament P have t < 1/2?!
# Try SA to minimize t WITH Q_y covering B_P included!
def sa_with_qy(b_cnt=4, nP=9, restarts=15, steps=120, seed=321):
    rng = random.Random(seed)
    best_t = Fraction(1)
    best_adj = None
    bp_mask = (1 << b_cnt) - 1
    for r in range(restarts):
        adj = [0]*nP
        for i in range(nP):
            for j in range(i+1, nP):
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        def ev(a):
            qks_cov = [(1 << i) | a[i] for i in range(nP)] + [bp_mask]
            hits = [i < b_cnt for i in range(nP)] + [False]
            k = len(qks_cov)
            c = [0]*k + [1]
            A_ub = [[1]*k + [0], [1 if h else 0 for h in hits] + [1]]
            b_ub = [1, 1]
            for v in range(nP):
                row = [0]*k + [1]
                for idx, cov in enumerate(qks_cov):
                    if (cov >> v) & 1: row[idx] = -1
                A_ub.append(row); b_ub.append(0)
            st, val, _ = solve_lp_exact(c, A_ub, b_ub)
            return val
        cur_t = ev(adj)
        if cur_t < best_t: best_t, best_adj = cur_t, adj[:]
        for s in range(steps):
            u, v = rng.randrange(nP), rng.randrange(nP)
            if u == v: continue
            if u > v: u, v = v, u
            ou, ov = adj[u], adj[v]
            if (adj[u] >> v) & 1: adj[u] ^= (1<<v); adj[v] |= (1<<u)
            else: adj[v] ^= (1<<u); adj[u] |= (1<<v)
            nt = ev(adj)
            if nt <= cur_t or rng.random() < 0.05:
                cur_t = nt
                if cur_t < best_t:
                    best_t, best_adj = cur_t, adj[:]
                    if best_t < Fraction(1, 2):
                        print(f"  EVEN WITH Q_y: FOUND t={best_t} < 1/2! b_cnt={b_cnt}, nP={nP}")
                        return best_t, best_adj
            else:
                adj[u], adj[v] = ou, ov
    print(f"SA with Q_y (covering B_P, avoiding v*) b_cnt={b_cnt}, nP={nP}: best_t={best_t}")
    return best_t, best_adj

sa_with_qy(4, 9, restarts=15, steps=100, seed=401)
sa_with_qy(5, 10, restarts=10, steps=80, seed=402)
