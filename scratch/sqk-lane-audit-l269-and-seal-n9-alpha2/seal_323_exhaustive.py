from fractions import Fraction
import itertools
import time
from explore import exact_wlqk_lp
from probe_all import exact_lp_with_constraint
from seal_323_probe import get_88_fails

def fast_qks_alpha2(n, adj):
    """Ultra-fast QK finder for alpha(D) <= 2 (only size 1 and 2 independent sets!)."""
    full = (1 << n) - 1
    nplus = [adj[u] | (1 << u) for u in range(n)]
    # Precompute 2-step reachability of each vertex u:
    reach2 = [0] * n
    for u in range(n):
        c1 = nplus[u]
        c2 = c1
        tmp = c1
        while tmp:
            b = tmp & -tmp
            c2 |= nplus[b.bit_length() - 1]
            tmp ^= b
        reach2[u] = c2

    qks = []
    # Singletons
    for u in range(n):
        if reach2[u] == full:
            qks.append((1 << u, nplus[u]))
    # Pairs (non-edges)
    for u in range(n):
        au = adj[u]
        r2u = reach2[u]
        npu = nplus[u]
        for v in range(u + 1, n):
            if ((au >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if (r2u | reach2[v]) == full:
                qks.append(((1 << u) | (1 << v), npu | nplus[v]))
    return qks

def fast_check_ge_half(n, qks, c_uM=None):
    full = (1 << n) - 1
    covs = []
    seen = set()
    for _, c in qks:
        if c == full:
            return True, 1 # single QK covers V
        if c not in seen:
            seen.add(c)
            covs.append(c)
    m = len(covs)
    if m == 0:
        return False, 0
    # Check Strong-P (pair of QKs covering V)
    for i in range(m):
        ci = covs[i]
        for j in range(i + 1, m):
            if (ci | covs[j]) == full:
                return True, 2 # Strong-P
    # Check uniform over covs
    ok = True
    for v in range(n):
        if 2 * sum((c >> v) & 1 for c in covs) < m:
            ok = False; break
    if ok:
        return True, 3 # uniform
    # Exact Fraction Simplex (unconstrained first)
    t, _, _ = exact_wlqk_lp(n, qks)
    if t >= Fraction(1, 2):
        return True, 4 # exact unconstrained LP
    if c_uM is not None:
        t2, _, _ = exact_lp_with_constraint(n, qks, [(c_uM, Fraction(1, 2))])
        if t2 >= Fraction(1, 2):
            return True, 5 # exact constrained LP
    return False, -1

def seal_all_111(fails_111):
    t0 = time.time()
    c_uM = [1, 0, 0, 0, 0, 0, 1, 1, 1] # w(u*) + w(M^-) <= 1/2
    total_valid = 0
    total_fails = 0
    methods = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0}
    # Precompute all (a1B, a2B) pairs? Better: loop bm -> r_a -> a1M -> a1B -> a2B with alpha<=2 pruning
    for idx, bm in enumerate(fails_111):
        # bm has only 0 and 2 (no B->M arcs)
        # Precompute forbidden (a1M, a1B): if a1B[i]==0 and ((a1M>>j)&1)==0 and bm[3*i+j]==0 -> indep 3!
        # Precompute for each a1M the valid a1B list
        valid_a1B_by_a1M = []
        for a1M in range(8):
            lst = []
            for a1B in itertools.product((0, 1, 2), repeat=3):
                bad = False
                for i in range(3):
                    if a1B[i] == 0:
                        for j in range(3):
                            if ((a1M >> j) & 1) == 0 and bm[3*i + j] == 0:
                                bad = True; break
                    if bad: break
                if not bad:
                    lst.append(a1B)
            valid_a1B_by_a1M.append(lst)

        base_adj = [0]*9
        base_adj[0] = (1<<1) | (1<<2)
        base_adj[2] = (1<<6) | (1<<7) | (1<<8) # a2 -> M^- completely!
        base_adj[3] = (1<<4); base_adj[4] = (1<<5); base_adj[5] = (1<<3)
        base_adj[6] = (1<<7) | (1<<0); base_adj[7] = (1<<8) | (1<<0); base_adj[8] = (1<<6) | (1<<0)
        for i in range(3):
            for j in range(3):
                if bm[3*i+j] == 2:
                    base_adj[6+j] |= (1<<(3+i))

        all_a2B = list(itertools.product((0, 1, 2), repeat=3))
        for a1M in range(8):
            m_to_a1 = [((a1M >> j) & 1) << 1 for j in range(3)]
            for a1B in valid_a1B_by_a1M[a1M]:
                for a2B in all_a2B:
                    a12_conflict = any(a1B[i] == 0 and a2B[i] == 0 for i in range(3))
                    for r_a in ((1, 2) if a12_conflict else (0, 1, 2)):
                        adj = list(base_adj)
                        if r_a == 1: adj[1] |= (1<<2)
                        elif r_a == 2: adj[2] |= (1<<1)
                        for j in range(3):
                            adj[6+j] |= m_to_a1[j]
                        for i in range(3):
                            if a1B[i] == 1: adj[1] |= (1<<(3+i))
                            elif a1B[i] == 2: adj[3+i] |= (1<<1)
                            if a2B[i] == 1: adj[2] |= (1<<(3+i))
                            elif a2B[i] == 2: adj[3+i] |= (1<<2)
                        total_valid += 1
                        qks = fast_qks_alpha2(9, adj)
                        ok, m_id = fast_check_ge_half(9, qks, c_uM)
                        if ok:
                            methods[m_id] += 1
                        else:
                            total_fails += 1
                            print(f"  FAIL 111! idx={idx} bm={bm} r_a={r_a} a1M={a1M:03b} a1B={a1B} a2B={a2B}")
    print(f"SEAL 111 (all 64 canonical bm): valid={total_valid}, fails={total_fails}, methods={methods}, time={time.time()-t0:.1f}s")

def seal_all_000(fails_000):
    t0 = time.time()
    c_uM = [1, 0, 0, 0, 0, 0, 1, 1, 1]
    total_valid = 0
    total_fails = 0
    methods = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0}
    for idx, bm in enumerate(fails_000):
        valid_aB_by_aM = []
        for aM in range(8):
            lst = []
            for aB in itertools.product((0, 1, 2), repeat=3):
                bad = False
                for i in range(3):
                    if aB[i] == 0:
                        for j in range(3):
                            if ((aM >> j) & 1) == 0 and bm[3*i + j] == 0:
                                bad = True; break
                    if bad: break
                if not bad:
                    lst.append(aB)
            valid_aB_by_aM.append(lst)

        base_adj = [0]*9
        base_adj[0] = (1<<1) | (1<<2)
        base_adj[3] = (1<<4); base_adj[4] = (1<<5); base_adj[5] = (1<<3)
        base_adj[6] = (1<<7) | (1<<0); base_adj[7] = (1<<8) | (1<<0); base_adj[8] = (1<<6) | (1<<0)
        for i in range(3):
            for j in range(3):
                if bm[3*i+j] == 1: base_adj[3+i] |= (1<<(6+j))
                elif bm[3*i+j] == 2: base_adj[6+j] |= (1<<(3+i))

        # By a1 <-> a2 symmetry, only r_a in {0, 1} (and for r_a == 0, canonicalize (a1M, a1B) <= (a2M, a2B))
        for a1M in range(8):
            for a2M in range(8):
                m_conflict = any(((a1M >> j) & 1) == 0 and ((a2M >> j) & 1) == 0 for j in range(3))
                for a1B in valid_aB_by_aM[a1M]:
                    has_a1_to_B = (1 in a1B)
                    for a2B in valid_aB_by_aM[a2M]:
                        # SC requires A -> B nonempty (since A !-> M^-)
                        if not (has_a1_to_B or (1 in a2B)):
                            continue
                        b_conflict = any(a1B[i] == 0 and a2B[i] == 0 for i in range(3))
                        ra_list = [1]
                        if not m_conflict and not b_conflict and (a1M, a1B) <= (a2M, a2B):
                            ra_list.append(0)
                        for r_a in ra_list:
                            # Require delta^+ >= 1 for a1, a2 (SC)
                            if r_a == 0 and not has_a1_to_B:
                                continue
                            if not (1 in a2B): # a2 has no arc to M^- and no arc to a1 (since r_a in {0,1})!
                                continue
                            adj = list(base_adj)
                            if r_a == 1: adj[1] |= (1<<2)
                            for j in range(3):
                                if (a1M >> j) & 1: adj[6+j] |= (1<<1)
                                if (a2M >> j) & 1: adj[6+j] |= (1<<2)
                            for i in range(3):
                                if a1B[i] == 1: adj[1] |= (1<<(3+i))
                                elif a1B[i] == 2: adj[3+i] |= (1<<1)
                                if a2B[i] == 1: adj[2] |= (1<<(3+i))
                                elif a2B[i] == 2: adj[3+i] |= (1<<2)
                            total_valid += 1
                            qks = fast_qks_alpha2(9, adj)
                            ok, m_id = fast_check_ge_half(9, qks, c_uM)
                            if ok:
                                methods[m_id] += 1
                            else:
                                total_fails += 1
                                print(f"  FAIL 000! idx={idx} bm={bm} r_a={r_a} a1M={a1M:03b} a2M={a2M:03b} a1B={a1B} a2B={a2B}")
    print(f"SEAL 000 (all 24 canonical bm): valid={total_valid}, fails={total_fails}, methods={methods}, time={time.time()-t0:.1f}s")

if __name__ == "__main__":
    f0, f1 = get_88_fails()
    seal_all_111(f1)
    seal_all_000(f0)
