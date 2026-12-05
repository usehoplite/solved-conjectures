import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact
from explore_b3 import get_kings_and_qks, check_jss

# 1. Adversarial test for Dominator-Star |Y|=2 (c=0, Y={1,2}, 1->2) with large N^+(0) in X
def test_adversarial_k2k1_large_nc():
    # Try n=7: c=0, Y={1,2} (1->2), X={3,4,5,6}
    # Put 0->3, 0->4 (so N^+(0) = {3,4}), and 5->0, 6->0 (so S={5,6} beats 0)
    rng = random.Random(2026)
    fails = 0
    min_t = Fraction(1)
    for t in range(400):
        n = 7
        und = [[True]*n for _ in range(n)]
        for i in range(n): und[i][i] = False
        und[0][1] = und[1][0] = False
        und[0][2] = und[2][0] = False
        # randomly drop some edges in X or between Y and X while keeping alpha<=2
        adj = [0]*n
        adj[1] |= (1 << 2)
        adj[0] |= (1 << 3) | (1 << 4)
        adj[5] |= (1 << 0)
        adj[6] |= (1 << 0)
        for i in range(1, n):
            for j in range(i+1, n):
                if (i, j) == (1, 2): continue
                if rng.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        iss = [(i,) for i in range(n)]
        # (no other non-edges here, pure worst-case for singletons!)
        k = len(iss)
        c = [0]*k + [1]
        A_ub = [[1]*k + [0]]
        b_ub = [1]
        for v in range(n):
            row = [0]*k + [1]
            for idx, I in enumerate(iss):
                cov = (1 << I[0]) | adj[I[0]]
                if (cov >> v) & 1: row[idx] = -1
            A_ub.append(row); b_ub.append(0)
        st, val, _ = solve_lp_exact(c, A_ub, b_ub)
        if val < min_t: min_t = val
        if val < Fraction(1, 2):
            fails += 1
            if fails <= 3:
                print(f"  ADV K2+K1 FAIL! t={val} adj={adj}")
    print(f"Adversarial K2+K1 (large N^+(0), no extra ISs): fails={fails}/400, min_t={min_t}")

test_adversarial_k2k1_large_nc()

# 2. Reproduce the |B cap P| = 4 (12/25 < 1/2) obstruction in the restricted (B_P, K_P, v*) LP!
# What is the restricted (B_P, K_P, v*) LP?
# Vertices in P = B_P U K_P (say |B_P|=4, |K_P|=k_p), plus a unique heavy king v* in M.
# Every b in B_P has V \ N[b] = {v*} (so the ONLY QKs using b in the restricted family are {b, v*}!).
# Every x in K_P is a king (so {x} is a QK, and non-adj pairs in K_P are QKs).
# Also {v*} is a QK (or v* covers some subset of K_P, usually 0 of B_P since v* non-adj to B_P).
# Wait: in the restricted LP, we want to test JointStrongSim on P U {v*} using ONLY:
#  - QKs {b, v*} for b in B_P (covers N^+[b] U N^+[v*], hits v* in M)
#  - QKs I <= K_P (covers N^+[I], hits 0 in M)
#  - QK {v*} (covers N^+[v*], hits v* in M)
# Let's search for the exact 9-vertex (|B_P|=4, |K_P|=5) or (|B_P|=4, |K_P|=4, +v* => 9v) 12/25 obstruction!
def find_bp4_obstruction():
    rng = random.Random(193)
    # Try |B_P|=4 (0,1,2,3), |K_P|=4 (4,5,6,7) + v*=8 (total 9 vertices!)
    # Or |B_P|=4, |K_P|=5 (nP=9) + v*! Lane 193 said: "at |B cap P|=4 (nP=9, 12/25 < 1/2)"!
    # So nP = |B_P| + |K_P| = 9 => |B_P|=4, |K_P|=5!
    # In a tournament on B_P (4 vertices): the only non-acyclic tournament on 4 vertices is C_3 + 1 vertex
    # (either 1 dominates C_3 or C_3 dominates 1!).
    # Wait: if 0 beats 1,2,3 (dominates C_3), then {0, v*} covers all of B_P!
    # So to obstruct, C_3 MUST beat 3 (say 0->1->2->0, and 0,1,2 -> 3), OR wait:
    # Let's test 4-vertex semicomplete B_P = {0,1,2,3} where 0->1->2->0 and 0,1,2->3,
    # and K_P = {4,5,6,7,8} (5 vertices) where every x in K_P is adjacent to all B_P!
    best_t = Fraction(1)
    best_inst = None
    for trial in range(400):
        b_cnt = 4
        k_cnt = 5
        nP = b_cnt + k_cnt
        adj = [0]*nP
        # B_P: 0->1->2->0, and 0,1,2->3 (wait: or 3->0, 3->1, 2->3? That's strongly connected 4-tournament!)
        # Actually, strongly connected 4-tournament has NO dominator AND NO sink!
        # SC 4-tournament: 0->1->2->3->0, 0->2, 1->3! (scores 2,2,1,1)
        adj[0] |= (1<<1) | (1<<2)
        adj[1] |= (1<<2) | (1<<3)
        adj[2] |= (1<<3) | (1<<0)
        adj[3] |= (1<<0) | (1<<1) # wait 1->3 and 3->1 would be digon; make it 3->1? No: 0->1, 1->2, 2->3, 3->0, 0->2, 3->1 (scores: 0:2, 1:1, 2:1, 3:2)
        adj = [0]*nP
        adj[0] = (1<<1) | (1<<2)
        adj[1] = (1<<2)
        adj[2] = (1<<3) | (1<<0) # wait 0->2 and 2->0 is digon. Standard SC 4-tourn:
        # 0->1, 1->2, 2->3, 3->0, 0->2, 1->3 (wait: 0:1,2; 1:2,3; 2:3; 3:0 => 0->1->2->3->0, 0->2, 1->3: 0 beats 1,2; 1 beats 2,3; 2 beats 3; 3 beats 0. Check SC: 0->1->2->3->0. YES!)
        adj = [0]*nP
        adj[0] = (1<<1) | (1<<2)
        adj[1] = (1<<2) | (1<<3)
        adj[2] = (1<<3)
        adj[3] = (1<<0)
        # Random tournament on K_P and between B_P and K_P
        for i in range(b_cnt, nP):
            for j in range(i+1, nP):
                if rng.random() < 0.5: adj[i] |= (1<<j)
                else: adj[j] |= (1<<i)
        for b in range(b_cnt):
            for x in range(b_cnt, nP):
                # bias b -> x vs x -> b
                if rng.random() < 0.35: adj[b] |= (1<<x)
                else: adj[x] |= (1<<b)
        # Restricted QKs: {b, v*} for b in B_P (v* covers nothing in P, hits M at v*),
        # and {x} for x in K_P (hits nothing in M).
        # JointStrongSim on P U {v*}:
        # Pr[v in N^+[Q]] >= t for v in P, AND Pr[v* in Q] <= 1 - t (i.e. sum_{b in B_P} p_b <= 1 - t).
        # Variables: p_0..p_{nP-1}, t.
        # Maximize t s.t. sum p_i <= 1, sum_{b<4} p_b + t <= 1, and for each v in P: t - sum_{v in N^+[i]} p_i <= 0.
        c = [0]*nP + [1]
        A_ub = [[1]*nP + [0], [1]*b_cnt + [0]*k_cnt + [1]]
        b_ub = [1, 1]
        for v in range(nP):
            row = [0]*nP + [1]
            for i in range(nP):
                if i == v or ((adj[i] >> v) & 1):
                    row[i] = -1
            A_ub.append(row); b_ub.append(0)
        st, val, _ = solve_lp_exact(c, A_ub, b_ub)
        if val < best_t:
            best_t = val
            best_inst = (adj[:], val)
            if val < Fraction(1, 2):
                print(f"  FOUND |B_P|=4 OBSTRUCTION! trial={trial} t={val} adj={adj}")
    print(f"Best restricted |B_P|=4, nP=9 t = {best_t}")

find_bp4_obstruction()
