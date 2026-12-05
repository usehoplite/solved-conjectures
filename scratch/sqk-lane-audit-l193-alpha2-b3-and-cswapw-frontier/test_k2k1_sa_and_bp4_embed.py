import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact
from explore_b3 import get_kings_and_qks, check_jss

# 1. Hill-climb / SA on Dominator-Star |Y|=2 (c=0, Y={1,2}, 1->2, F={(0,1),(0,2)})
# Test BOTH tournament-minus-F (no other non-edges) AND general alpha<=2!
def eval_k2k1_star(n, adj):
    iss = []
    for i in range(n):
        iss.append((i,))
        for j in range(i+1, n):
            if ((adj[i] >> j) & 1) or ((adj[j] >> i) & 1): continue
            if (i, j) in [(0, 1), (0, 2)]: continue
            iss.append((i, j))
    k = len(iss)
    c = [0]*k + [1]
    A_ub = [[1]*k + [0]]
    b_ub = [1]
    for v in range(n):
        row = [0]*k + [1]
        for idx, I in enumerate(iss):
            cov = 0
            for u in I: cov |= (1 << u) | adj[u]
            if (cov >> v) & 1: row[idx] = -1
        A_ub.append(row); b_ub.append(0)
    st, val, _ = solve_lp_exact(c, A_ub, b_ub)
    return val

def sa_k2k1_star(n, restarts=15, steps=120, seed=196):
    rng = random.Random(seed)
    best_t = Fraction(1)
    best_adj = None
    for r in range(restarts):
        adj = [0]*n
        adj[1] |= (1 << 2)
        for i in range(n):
            for j in range(i+1, n):
                if (i, j) in [(0, 1), (0, 2), (1, 2)]: continue
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        cur_t = eval_k2k1_star(n, adj)
        if cur_t < best_t: best_t, best_adj = cur_t, adj[:]
        for s in range(steps):
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v: continue
            if u > v: u, v = v, u
            if (u, v) in [(0, 1), (0, 2), (1, 2)]: continue
            old_u, old_v = adj[u], adj[v]
            if (adj[u] >> v) & 1:
                adj[u] ^= (1 << v); adj[v] |= (1 << u)
            else:
                adj[v] ^= (1 << u); adj[u] |= (1 << v)
            nxt_t = eval_k2k1_star(n, adj)
            if nxt_t <= cur_t or rng.random() < 0.05:
                cur_t = nxt_t
                if cur_t < best_t:
                    best_t, best_adj = cur_t, adj[:]
                    if best_t < Fraction(1, 2):
                        print(f"  FOUND K2+K1 STAR CE! n={n} t={best_t} adj={best_adj}")
                        return best_t, best_adj
            else:
                adj[u], adj[v] = old_u, old_v
    print(f"SA K2+K1 star (tournament minus F) n={n}: best_t={best_t}")
    return best_t, best_adj

for n in [5, 6, 7]:
    sa_k2k1_star(n, restarts=12, steps=100, seed=100+n)

# 2. Embed the exact 12/25 |B_P|=4 obstruction with U(b) = {z_b} (z_b != v*)!
# adjP = [440, 113, 483, 470, 484, 200, 257, 322, 34] (9 vertices: B_P={0,1,2,3}, K_P={4,5,6,7,8})
# Dual weights: w_P = [5, 4, 2, 4, 2, 1, 0, 0, 0], w(v*) = 7.
# Remember: b=0 has N^-(0) cap K_P = [6]; b=1 has [7,8]; b=2 has [4]; b=3 has [5].
# Can we make v*=9 a king (with NO out-neighbors in P, or only into zero-weight 6,7,8!)
# AND make 0,1,2,3 non-kings WITHOUT any vertex y in K(D) beating all of {0,1,2,3}?!
# Try:
#   - v*=9: non-adjacent to 0,1,2,3; 9 -> 6,7,8 (zero weight!) and 4,5 -> 9 (so 9 is source-free!).
#     Wait: if 4 -> 9, then b=0,1,3 beat 4, so b=0,1,3 2-reach 9! That's fine if 0,1,2,3 fail to 2-reach ANOTHER vertex z_b!
#   - Add z_0, z_1, z_2, z_3? Wait: if z_0 in U(0) and V \ N[0] = {v*}, then N^-[z_0] <= N^-(0) U {v*}!
#     Look at N^-(0) in P:
adjP = [440, 113, 483, 470, 484, 200, 257, 322, 34]
print("\nExact N^-(b) inside P for the 12/25 obstruction:")
for b in range(4):
    in_p = [u for u in range(9) if (adjP[u] >> b) & 1]
    print(f"  b={b}: N^-(b) cap P = {in_p}")

# Test embedding where v*=9 has 6,7,8 -> 9? Wait: if 6 -> 9, then 2->6->9, 3->6->9, 1->6->9, only 0 doesn't 2-reach 9!
# Wait: for b=0, N^+(0) cap P = {3,4,5,7,8}. So if we add z_0=10 with ONLY {6, 9} -> 10 (and 10 -> all P \ {6}?! Wait: if 10 -> 0,1,2,3 then {10} is a king covering all B_P!)
# AHA!! What if z_0 = 10 ONLY beats 0 (and 1,2,3 -> 10)?!
# Wait: if 1 -> 10 and 10 -> 0, then 1 is fine, 0 fails to 2-reach 10!
# Let's build a real source-free alpha<=2 digraph containing adjP + v*=9 + z_0=10, z_1=11, z_2=12, z_3=13
# where EACH z_b is ONLY beaten by N^-(b) cap K_P (and v*=9) and z_b ONLY beats b (and loses to the other 3 b's!!)!
# Wait: if z_0 beats 0 and loses to 1,2,3, then z_0 is NOT a king covering all B_P!
# Let's check if z_0 is a king, if 0,1,2,3 are non-kings, if alpha<=2 holds, AND what breaks 12/25!!
nD = 14 # P=0..8, v*=9, z0=10, z1=11, z2=12, z3=13
adjD = adjP[:] + [0]*5
vstar = 9
zs = [10, 11, 12, 13]
# Make P U {z0..z3} a TOURNAMENT (all pairs adjacent!), and v* non-adj to 0..3, adj to 4..8 and z0..z3!
# Then V \ N[b] = {v*} for ALL b in 0..3, and alpha(D) = 2 automatically (since P U Z is a clique!)!
# Orient v* vs K_P: 4,5,6,7,8 -> v* (so v* has NO out-neighbors in P, and v* is source-free!).
for x in range(4, 9):
    adjD[x] |= (1 << vstar)
# Orient v* vs Z: v* -> z_b for all b (so v* 2-reaches all of P if z_b -> P? Wait: v* needs to 2-reach all P!).
for z in zs:
    adjD[vstar] |= (1 << z)
# Orient Z vs B_P: z_b -> b, and b' -> z_b for b' != b?
# Wait: if b' -> z_b, can b -> b' -> z_b? YES! If b -> b' and b' -> z_b, then b 2-reaches z_b!!
# SO for b to NOT 2-reach z_b: NO vertex in N^+(b) cap P can have an arc to z_b!
# That means for EVERY u in N^+[b] cap P, we MUST have z_b -> u!!
# WAIT A SECOND!! CHECK THAT!!
# Since N^+[b] cap P has b itself AND all out-neighbors of b in P:
# z_b MUST beat ALL of N^+[b] cap P!!
for b in range(4):
    z = zs[b]
    np_b = (1 << b) | adjP[b]
    for u in range(9):
        if (np_b >> u) & 1:
            adjD[z] |= (1 << u) # z_b -> u (required so b doesn't 2-reach z_b!)
        else:
            adjD[u] |= (1 << z) # u -> z_b
# Orient Z internally as a tournament (e.g. z0->z1->z2->z3->z0, z0->z2, z1->z3)
adjD[10] |= (1<<11) | (1<<12)
adjD[11] |= (1<<12) | (1<<13)
adjD[12] |= (1<<13)
adjD[13] |= (1<<10)

kings, qks = get_kings_and_qks(nD, adjD)
B = [v for v in range(nD) if v not in kings]
# Check source-free and alpha<=2
sf = all(any((adjD[u] >> v) & 1 for u in range(nD)) for v in range(nD))
t_full = check_jss(nD, adjD, qks)
print(f"\n14-vertex embedding D14 (z_b != v*, V\\N[b]={{v*}} for all b in B_P):")
print(f"  source-free={sf}, kings={kings}, B={B}, |qks|={len(qks)}, full JSS t* = {t_full}")

wP = [5, 4, 2, 4, 2, 1, 0, 0, 0]
m = 7
thresh = Fraction(sum(wP) - m, 2)
print(f"  Testing which QKs of D14 break the 12/25 Farkas dual (Phi >= {thresh}):")
for Q in qks:
    cov = 0
    for u in Q: cov |= (1 << u) | adjD[u]
    phi = sum(wP[v] for v in range(9) if (cov >> v) & 1) - (m if vstar in Q else 0)
    if phi >= thresh:
        print(f"    BREAKING QK Q={Q}: Phi={phi} (covers P-vertices {[v for v in range(9) if (cov>>v)&1]})")
