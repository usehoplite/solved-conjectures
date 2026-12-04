#!/usr/bin/env python3
from fractions import Fraction
from itertools import combinations
from sqk_exact import out_adj, in_adj, is_source_free, enumerate_qks, solve_fsqk_exact, dom2, is_qk
from test_g9_a5 import check_a5_per_pivot


def is_indom_free(n, adj):
    radj = in_adj(n, adj)
    for u in range(n):
        for v in range(n):
            if u != v and (radj[u] & ~radj[v]) == 0:
                return False
    return True


def is_oriented(n, adj):
    radj = in_adj(n, adj)
    return all((adj[u] & radj[u]) == 0 for u in range(n))


def chromatic_number(n, adj):
    radj = in_adj(n, adj)
    undir = [adj[u] | radj[u] for u in range(n)]
    for k in range(1, n + 1):
        col = [-1] * n
        def dfs(idx):
            if idx == n:
                return True
            used = 0
            m = undir[idx]
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                if col[v] >= 0:
                    used |= (1 << col[v])
                m ^= lsb
            for c in range(k):
                if not ((used >> c) & 1):
                    col[idx] = c
                    if dfs(idx + 1):
                        return True
            col[idx] = -1
            return False
        if dfs(0):
            return k
    return n


def is_indep_set(verts, adj):
    mask = 0
    for v in verts:
        mask |= (1 << v)
    for v in verts:
        if adj[v] & mask:
            return False
    return True


# 1. Verify n=9 and n=10 sf+indomF+chi>=5 graphs from sa_target3_indomfree
G9_arcs = [(0,1),(1,2),(1,5),(1,8),(2,5),(2,6),(2,7),(3,0),(3,6),(4,0),(4,1),(4,2),(4,7),(5,4),(5,8),(6,1),(6,4),(6,5),(7,5),(8,3)]
G10_arcs = [(0,2),(0,4),(0,6),(0,9),(1,0),(1,2),(1,3),(1,4),(1,7),(1,9),(2,3),(3,0),(3,5),(3,7),(4,3),(4,6),(4,7),(4,9),(5,0),(5,4),(6,8),(7,0),(7,5),(7,9),(8,1),(9,2),(9,5),(9,6)]

for name, n, arcs in [("G9_tight", 9, G9_arcs), ("G10_tight", 10, G10_arcs)]:
    adj = out_adj(n, arcs)
    qks = enumerate_qks(n, adj)
    val, mu, w = solve_fsqk_exact(list(range(n)), qks)
    supp = [v for v in range(n) if w[v] > 0]
    print(f"{name}: n={n}, sf={is_source_free(n, adj)}, oriented={is_oriented(n, adj)}, indomF={is_indom_free(n, adj)}, chi={chromatic_number(n, adj)}")
    print(f"   |Q(D)|={len(qks)}, EXACT val_FSQK={val}, supp(w*)={supp} (is_IS={is_indep_set(supp, adj)})")
    print(f"   w* = { {v: str(w[v]) for v in supp} }")
    # Also check val_Q on supp(w*) if IS
    if is_indep_set(supp, adj):
        val_q, _, _ = solve_fsqk_exact(supp, qks)
        print(f"   val_FSQK(D; supp) = {val_q}")

# 2. Test circulant oriented back-arc gadgets on C_5(1,2)^+ (10v) and Paley_7^+ (14v) for A5-pruned(opt1v)
print("\n--- Testing oriented circulant gadgets for A5-pruned(opt1v) ---")
for base_name, m, out_ds in [("C5(1,2)^+", 5, [1, 2]), ("Paley7^+", 7, [1, 2, 4]), ("C7(1,2,3)^+", 7, [1, 2, 3])]:
    found = False
    for r in range(1, m):
        for ds in combinations(range(1, m), r):
            arcs = []
            for i in range(m):
                for d in out_ds:
                    arcs.append((i, (i + d) % m))
                arcs.append((i, m + i))
                for d in ds:
                    arcs.append((m + (i + d) % m, i))
            adj = out_adj(2 * m, arcs)
            Q = list(range(m, 2 * m))
            w = {q: Fraction(1, m) for q in Q}
            # By cyclic symmetry, only need to check pivot u=0!
            all_mask = (1 << (2 * m)) - 1
            Qmask = ((1 << m) - 1) << m
            sub = all_mask & ~(1 | adj[0])
            qks_sub = enumerate_qks(2 * m, adj, sub)
            best_u0 = Fraction(2)
            for qp in qks_sub:
                out_qp = 0
                mm = qp
                while mm:
                    lsb = mm & -mm
                    v = lsb.bit_length() - 1
                    out_qp |= adj[v]
                    mm ^= lsb
                F_raw = qp | (0 if (out_qp & 1) else 1)
                # Best subset of F_raw
                fq = [q for q in Q if (F_raw >> q) & 1]
                base = F_raw & ~Qmask
                k = len(fq)
                for mask in range(1 << k):
                    cand = base
                    cnt = 0
                    for j in range(k):
                        if (mask >> j) & 1:
                            cand |= (1 << fq[j])
                            cnt += 1
                    if Fraction(cnt, m) < best_u0 and dom2(cand, adj, all_mask) == all_mask:
                        best_u0 = Fraction(cnt, m)
            if best_u0 > Fraction(1, 2):
                print(f"REFUTED ORIENTED A5-pruned(opt-IS) on {base_name} with back_ds={ds}: val={best_u0} > 1/2! (n={2*m})")
                found = True
                break
        if found:
            break
    if not found:
        print(f"No oriented circulant refutation on {base_name}")
