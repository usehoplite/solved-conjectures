import random
from fractions import Fraction
from analyze_ce import analyze, exact_maximin
from check_fh_and_1cov import solve_fh_exact

# 1. Search for a tournament S2 = B U M (no arcs S2 -> {1,2,3}, arcs B -> 0, arcs {1,2,3} -> M)
#    such that:
#    (a) D is indom-free (and ideally weak-indom-free & outdom-free)
#    (b) Either NO m in M 2-dominates B (=> Q_1cov(0) = empty!)
#    (c) Or |B| = 1 and K_w in M has maximin < 1/2 (=> t(0) < 1 even with |B(0)| = 1!)

def build_cobip_from_S2(kB, kM, s2_arcs, nplus_to_M=True):
    # S1 = {0, 1, 2, 3}: 0 -> {1,2,3}, 1->2->3->1
    # B = {4 .. 4+kB-1}, M = {4+kB .. 4+kB+kM-1}
    n = 4 + kB + kM
    arcs = [(0,1), (0,2), (0,3), (1,2), (2,3), (3,1)]
    for i in range(kB):
        arcs.append((4 + i, 0))
    for u, v in s2_arcs:
        arcs.append((4 + u, 4 + v))
    if nplus_to_M:
        for j in range(kM):
            arcs.append((1 + (j % 3), 4 + kB + j))
    return n, arcs

def check_indom_free(n, arcs):
    out = [0] * n
    inn = [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
        inn[v] |= 1 << u
    for u in range(n):
        ou = out[u]
        iu = inn[u]
        while ou:
            v = (ou & -ou).bit_length() - 1
            ou &= ou - 1
            if (iu & ~inn[v]) == 0:
                return False
    return True

rng = random.Random(42)

print("=== Test 1: Co-bipartite indom-free with Q_1cov(0) = empty ===")
found_empty = None
for kB, kM in [(3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]:
    sz = kB + kM
    B_mask = (1 << kB) - 1
    for trial in range(25000):
        # Random tournament on sz vertices
        s2_out = [0] * sz
        s2_arcs = []
        for i in range(sz):
            for j in range(i + 1, sz):
                # Bias M -> B slightly sparse so M doesn't 2-dominate B
                if i < kB and j >= kB:
                    p_ij = 0.72
                else:
                    p_ij = 0.5
                if rng.random() < p_ij:
                    s2_out[i] |= 1 << j
                    s2_arcs.append((i, j))
                else:
                    s2_out[j] |= 1 << i
                    s2_arcs.append((j, i))
        # Check that NO m in [kB..sz-1] 2-dominates all of B in S2
        ok = True
        for m in range(kB, sz):
            p1 = (1 << m) | s2_out[m]
            p2 = p1
            tmp = p1
            while tmp:
                u = (tmp & -tmp).bit_length() - 1
                tmp &= tmp - 1
                p2 |= s2_out[u]
            if (B_mask & ~p2) == 0:
                ok = False
                break
        if not ok:
            continue
        n, arcs = build_cobip_from_S2(kB, kM, s2_arcs, nplus_to_M=True)
        if check_indom_free(n, arcs):
            found_empty = (kB, kM, n, arcs)
            print(f"FOUND! kB={kB}, kM={kM}, n={n} at trial {trial}")
            break
    if found_empty:
        break

if found_empty:
    kB, kM, n, arcs = found_empty
    analyze(f"G{n}_cobip_empty_1cov", n, arcs)
    print("  EXACT val_FH(Q_1) =", solve_fh_exact(n, arcs, restrict_1cov=False))
else:
    print("No empty Q_1cov(0) found in random S2 search.")

print("\n=== Test 2: Co-bipartite indom-free with |B(0)| = 1 and t(0) < 1 ===")
# Take M = 5-vertex tournament on {1,2,3,4,5} (in S2 indexing, where 0 is the single blocker w!)
# In a 5-vertex tournament, try random tournaments on S2 of size 1 + kM (kM = 5, 6)
# such that D is indom-free and K_w = {m in M : m is a king of S2[M] and m 2-dominates 0 in S2}
# fails to cover M to 1/2!
found_b1 = None
for kM in [5, 6, 7]:
    sz = 1 + kM
    M_mask = ((1 << sz) - 1) ^ 1
    for trial in range(15000):
        s2_out = [0] * sz
        s2_arcs = []
        for i in range(sz):
            for j in range(i + 1, sz):
                if i == 0:
                    # Bias w -> M so few vertices in M beat w
                    p_ij = 0.78
                else:
                    p_ij = 0.5
                if rng.random() < p_ij:
                    s2_out[i] |= 1 << j
                    s2_arcs.append((i, j))
                else:
                    s2_out[j] |= 1 << i
                    s2_arcs.append((j, i))
        # Find all m in M that 2-dominate ALL of S2 (since Q = {0, m} must 2-dominate B U M = S2)
        good_m = []
        for m in range(1, sz):
            p1 = (1 << m) | s2_out[m]
            p2 = p1
            tmp = p1
            while tmp:
                u = (tmp & -tmp).bit_length() - 1
                tmp &= tmp - 1
                p2 |= s2_out[u]
            if p2 == (1 << sz) - 1:
                good_m.append(m)
        if not good_m:
            continue
        # Quick check: is some z in M uncovered by N+[good_m] or is maximin < 1/2?
        uni = 0
        for m in good_m:
            uni |= (1 << m) | s2_out[m]
        if (M_mask & ~uni) != 0:
            n, arcs = build_cobip_from_S2(1, kM, s2_arcs, nplus_to_M=True)
            if check_indom_free(n, arcs):
                found_b1 = (kM, n, arcs)
                print(f"FOUND (uncovered z in M)! kM={kM}, n={n} at trial {trial}")
                break
        else:
            # Check exact maximin on M
            rows = [[Fraction(1) if ((s2_out[m] | (1 << m)) >> z) & 1 else Fraction(0) for m in good_m]
                    for z in range(1, sz)]
            val = exact_maximin(rows)
            if val < Fraction(1, 2):
                n, arcs = build_cobip_from_S2(1, kM, s2_arcs, nplus_to_M=True)
                if check_indom_free(n, arcs):
                    found_b1 = (kM, n, arcs)
                    print(f"FOUND (val={val} < 1/2)! kM={kM}, n={n} at trial {trial}")
                    break
    if found_b1:
        break

if found_b1:
    kM, n, arcs = found_b1
    analyze(f"G{n}_cobip_B1_fail_t", n, arcs)
    print("  EXACT val_FH(Q_1) =", solve_fh_exact(n, arcs, restrict_1cov=False))
else:
    print("No |B(0)|=1 co-bipartite failure found.")
