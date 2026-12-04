#!/usr/bin/env python3
"""
Exact Fraction verification suite for Lane: Universal DH/FH via Reverse-Lifting Induction,
Blocked alpha(D)<=2 Closure, and 4-Colorable DH/FH.
"""
from fractions import Fraction
import random
from probe_blocked_alpha2 import (
    all_qks, closed_out, maximal_qk_covs, exact_fh_lp, is_alpha_le2, blocked_info
)
from test_h10_and_4col12 import build_true_h10, bipartite_1kernel
from probe_both_theorems import king_project, test_extend_thm5_on_blocked

def is_indep(n, out, S):
    for u in range(n):
        if (S >> u) & 1:
            if out[u] & S:
                return False
    return True

def is_qk(n, out, Q):
    if not is_indep(n, out, Q):
        return False
    n1 = closed_out(out, Q)
    n2 = closed_out(out, n1)
    return n2 == (1 << n) - 1

def verify_dh(n, out, assign_q):
    assert len(assign_q) == n
    covs = []
    for x in range(n):
        assert is_qk(n, out, assign_q[x]), f"Q_{x} not a QK!"
        c = closed_out(out, assign_q[x])
        assert (c >> x) & 1, f"H1 fails at {x}!"
        covs.append(c)
    for x in range(n):
        for y in range(x + 1, n):
            assert ((covs[x] >> y) & 1) or ((covs[y] >> x) & 1), f"H2 fails at ({x},{y})!"
    return covs

def verify_qlqk_exact(n, covs, rng, trials=5):
    for _ in range(trials):
        weights = [Fraction(rng.randint(1, 20)) for _ in range(n)]
        tot = sum(weights)
        f = [w / tot for w in weights]
        lhs = sum(f[x] * sum(f[y] for y in range(n) if (covs[x] >> y) & 1) for x in range(n))
        rhs = Fraction(1, 2) + Fraction(1, 2) * sum(v * v for v in f)
        assert lhs >= rhs, f"QLQK failed: {lhs} < {rhs}"

def induced(n, out, mask):
    n2o = [v for v in range(n) if (mask >> v) & 1]
    k = len(n2o)
    out_sub = [0] * k
    for i in range(k):
        for j in range(k):
            if (out[n2o[i]] >> n2o[j]) & 1:
                out_sub[i] |= (1 << j)
    return k, out_sub, n2o

def test_theorem1_reverse_lifting():
    rng = random.Random(101)
    checks = 0
    for _ in range(100):
        n = rng.randint(6, 8)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.35: out[i] |= (1 << j)
                elif r < 0.70: out[j] |= (1 << i)
                elif r < 0.80: out[i] |= (1 << j); out[j] |= (1 << i)
        # Pick any independent set Q*
        qstar = 0
        for v in range(n):
            if is_indep(n, out, qstar | (1 << v)) and rng.random() < 0.5:
                qstar |= (1 << v)
        if qstar == 0: qstar = 1
        A = closed_out(out, qstar)
        R = ((1 << n) - 1) & ~A
        k, outR, n2o = induced(n, out, R)
        qksR = all_qks(k, outR) if k > 0 else [0]
        for qr_sub in qksR[:5]:
            qr = sum(1 << n2o[j] for j in range(k) if (qr_sub >> j) & 1)
            open_out_qr = closed_out(out, qr) & ~qr
            qtilde = qr | (qstar & ~open_out_qr)
            assert is_qk(n, out, qtilde), "Reverse-lift not a QK!"
            cov_t = closed_out(out, qtilde)
            assert (cov_t & qstar) == qstar, "Disjoint surplus Q* subset N+[Q_tilde] failed!"
            cov_r_in_R = sum(1 << n2o[j] for j in range(k) if (closed_out(outR, qr_sub) >> j) & 1)
            assert (cov_t & cov_r_in_R) == cov_r_in_R, "N+_{D[R]}[Q_r] not preserved!"
            checks += 1
    print(f"[PASS] Theorem 1 (Universal Independent-Set Reverse-Lifting & Disjoint Surplus): {checks} exact checks.")

def test_theorem2_refutation_c9():
    n = 9
    out = [0] * n
    for u in range(n):
        out[u] |= (1 << ((u + 1) % n)) | (1 << ((u + 4) % n))
    # Verify 3-colorable: color v by v % 3
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                assert u % 3 != v % 3
    # Single-vertex RL at v=0 (vertex-transitive => all v equivalent)
    qstar = 1 << 0
    A = closed_out(out, qstar)
    assert A == ((1 << 0) | (1 << 1) | (1 << 4))
    R = ((1 << n) - 1) & ~A
    k, outR, n2o = induced(n, out, R)
    assert n2o == [2, 3, 5, 6, 7, 8]

    qks_D = all_qks(n, out)
    covs_D = sorted({closed_out(out, q) for q in qks_D})
    qks_R = all_qks(k, outR)
    covs_R = [closed_out(outR, q) for q in qks_R]
    domR = [[j for j, c in enumerate(covs_R) if (c >> i) & 1] for i in range(k)]
    a_verts = [0, 1, 4]

    dr_dh_count = 0
    rl_success_count = 0
    chosenR = [-1] * k
    def btR(idx):
        nonlocal dr_dh_count, rl_success_count
        if idx == k:
            dr_dh_count += 1
            # Lift and check flex-A
            lift_cov = {}
            for i in range(k):
                r = n2o[i]
                qr = sum(1 << n2o[j] for j in range(k) if (qks_R[chosenR[i]] >> j) & 1)
                open_out_qr = closed_out(out, qr) & ~qr
                qt = qr | (qstar & ~open_out_qr)
                assert is_qk(n, out, qt)
                lift_cov[r] = closed_out(out, qt)
            domA = []
            for x in a_verts:
                req = (1 << x)
                for r in n2o:
                    if not ((lift_cov[r] >> x) & 1):
                        req |= (1 << r)
                d = [c for c in covs_D if (c & req) == req]
                if not d:
                    return
                domA.append(d)
            # Check DH on A
            for c0 in domA[0]:
                for c1 in domA[1]:
                    if not (((c0 >> 1) & 1) or ((c1 >> 0) & 1)): continue
                    for c4 in domA[2]:
                        if not (((c0 >> 4) & 1) or ((c4 >> 0) & 1)): continue
                        if not (((c1 >> 4) & 1) or ((c4 >> 1) & 1)): continue
                        rl_success_count += 1
                        return
            return
        for cid in domR[idx]:
            if all(((covs_R[cid] >> j) & 1) or ((covs_R[chosenR[j]] >> idx) & 1) for j in range(idx)):
                chosenR[idx] = cid
                btR(idx + 1)
                chosenR[idx] = -1
    btR(0)
    assert dr_dh_count == 18 and rl_success_count == 0

    # Verify QK Reverse-Lifting with Q* = {0, 3, 6} SUCCEEDS on C_9(1,4)!
    q036 = (1 << 0) | (1 << 3) | (1 << 6)
    assert is_qk(n, out, q036)
    A2 = closed_out(out, q036) # {0,1,3,4,6,7}
    R2 = ((1 << n) - 1) & ~A2  # {2,5,8}, independent set!
    assert is_indep(n, out, R2)
    # Unique QK of D[R2] is R2 itself; lift R2 with Q* = {0,3,6}
    open_out_R2 = closed_out(out, R2) & ~R2
    qtilde_R2 = R2 | (q036 & ~open_out_R2)
    assert is_qk(n, out, qtilde_R2)
    # Assign Q_x = q036 for x in A2 and qtilde_R2 for x in R2? Wait: R2={2,5,8} has arcs 2->3,6; 5->6,0; 8->0,3
    # So R2 covers {0,3,6}, wait {1,4,7} missed by qtilde_R2, so assign Q_x for x in {1,4,7} = {1,4,7} in Q(C_9(1,4))!
    q147 = (1 << 1) | (1 << 4) | (1 << 7)
    assign = [q036 if v in (0,3,6) else (q147 if v in (1,4,7) else qtilde_R2) for v in range(n)]
    covs = verify_dh(n, out, assign)
    verify_qlqk_exact(n, covs, random.Random(2), 10)
    print(f"[PASS] Theorem 2 (Exact Refutation of Single-Vertex RL DH Induction on C_9(1,4)): all {dr_dh_count}/18 D[R] DH assignments fail flex-A (0/18); QK RL on {{0,3,6}} succeeds.")

def test_theorem3_blocker_lemmas():
    rng = random.Random(303)
    # 1. Blocker Non-3-Cycle Lemma on 100 random digraphs
    for _ in range(100):
        n = rng.randint(5, 9)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.35: out[i] |= (1 << j)
                elif r < 0.70: out[j] |= (1 << i)
                elif r < 0.80: out[i] |= (1 << j); out[j] |= (1 << i)
        bl = blocked_info(n, out)
        # Check no 2-cycle and no 3-cycle in blocker relation w ->_B x (w in bl[x])
        for x in range(n):
            for y in range(n):
                if ((bl[x] >> y) & 1):
                    assert not ((bl[y] >> x) & 1), "2-cycle in blockers!"
                    for z in range(n):
                        if ((bl[y] >> z) & 1):
                            assert not ((bl[z] >> x) & 1), "3-cycle in blockers!"

    # 2. Single-Blocker 1-Out-Coveredness in in-domination-free alpha(D)<=2
    single_blocker_checks = 0
    for _ in range(2000):
        if single_blocker_checks >= 100: break
        n = rng.randint(6, 9)
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5: out[i] |= (1 << j)
                else: out[j] |= (1 << i)
        for _ in range(n * 2):
            u, v = rng.randrange(n), rng.randrange(n)
            if u == v: continue
            hu, hv = (out[u] >> v) & 1, (out[v] >> u) & 1
            out[u] &= ~(1 << v); out[v] &= ~(1 << u)
            if not is_alpha_le2(n, out):
                if hu: out[u] |= (1 << v)
                if hv: out[v] |= (1 << u)
        in_m = [sum(1 << u for u in range(n) if (out[u] >> v) & 1) for v in range(n)]
        if any(in_m[v] == 0 for v in range(n)): continue
        if any(((out[w] >> v) & 1) and ((in_m[w] & ~in_m[v]) == 0) for w in range(n) for v in range(n)): continue
        bl = blocked_info(n, out)
        all_m = (1 << n) - 1
        for x in range(n):
            if bl[x].bit_count() == 1:
                w = bl[x].bit_length() - 1
                M_mask = all_m & ~(out[x] | in_m[x] | (1 << x))
                cand_y0 = M_mask & in_m[w]
                assert cand_y0 != 0, "In-domination-free must have y0 in M(x) cap N-(w)!"
                y0 = (cand_y0 & -cand_y0).bit_length() - 1
                verts = [v for v in range(n) if (M_mask >> v) & 1]
                k = len(verts)
                out_sub = [0] * k
                for i in range(k):
                    for j in range(k):
                        if (out[verts[i]] >> verts[j]) & 1: out_sub[i] |= (1 << j)
                u = verts[king_project(k, out_sub, verts.index(y0))]
                Q = (1 << x) | (1 << u)
                assert is_qk(n, out, Q), "Constructive {x, k_x(y0)} not a QK!"
                assert (closed_out(out, Q) & (out[x] | (1 << x))) == (out[x] | (1 << x))
                single_blocker_checks += 1
    print(f"[PASS] Theorem 3 (Blocker Non-3-Cycle Lemma + In-Dom-Free Single-Blocker 1-Out-Coveredness for alpha<=2): {single_blocker_checks} exact constructive checks.")

def test_h10_star():
    out = build_true_h10(random.Random(1))
    n = 10
    assert is_alpha_le2(n, out)
    # Verify co-bipartite: S1 = {0,1,2,3}, S2 = {4,5,6,7,8,9} are both semicomplete!
    for S in ([0,1,2,3], [4,5,6,7,8,9]):
        for i in range(len(S)):
            for j in range(i + 1, len(S)):
                u, v = S[i], S[j]
                assert ((out[u] >> v) & 1) or ((out[v] >> u) & 1)
    qks = all_qks(n, out)
    uq = 0
    for q in qks: uq |= q
    outside = [v for v in range(n) if not ((uq >> v) & 1)]
    assert outside == [0, 7, 8, 9]
    max_covs, _ = maximal_qk_covs(n, out)
    assert not any((m & (out[0] | 1)) == (out[0] | 1) for m in max_covs), "0 should fail 1-out-coveredness"
    # Explicit DH assignment
    assign = [
        (1<<2)|(1<<5), (1<<3)|(1<<5), (1<<1)|(1<<5), (1<<2)|(1<<6), (1<<1)|(1<<6),
        (1<<2)|(1<<4), (1<<2)|(1<<5), (1<<2)|(1<<5), (1<<2)|(1<<5), (1<<2)|(1<<5)
    ]
    covs = verify_dh(n, out, assign)
    verify_qlqk_exact(n, covs, random.Random(404), 20)
    val, _ = exact_fh_lp(n, max_covs)
    assert val == Fraction(1)
    ok_ext, val_ext, _ = test_extend_thm5_on_blocked(n, out)
    assert ok_ext and val_ext == Fraction(1)
    print(f"[PASS] Symmetric H10* (co-bipartite alpha=2, outside_QK={outside}, 0 fails 1-out-covered): explicit DH + exact val_FH=1 + Thm5 extension=1 + 20 QLQK checks PASS.")

def thm3_3col_dh_py(n, out, col):
    if n == 0: return []
    in_m = [sum(1 << u for u in range(n) if (out[u] >> v) & 1) for v in range(n)]
    src = sum(1 << v for v in range(n) if in_m[v] == 0)
    if src:
        A = closed_out(out, src)
        R = ((1 << n) - 1) & ~A
        k, outR, n2o = induced(n, out, R)
        colR = [col[v] for v in n2o]
        dr_q = thm3_3col_dh_py(k, outR, colR)
        res = [0] * n
        any_q = src | (sum(1 << n2o[j] for j in range(k) if (dr_q[0] >> j) & 1) if k > 0 else 0)
        for v in range(n):
            if (A >> v) & 1: res[v] = any_q
        for i in range(k):
            res[n2o[i]] = src | sum(1 << n2o[j] for j in range(k) if (dr_q[i] >> j) & 1)
        return res
    K = [0, 0, 0]
    for c in range(3):
        c2 = (c + 1) % 3
        mask = sum(1 << v for v in range(n) if col[v] in (c, c2))
        K[c] = bipartite_1kernel(n, out, mask)
    return [K[col[v]] for v in range(n)]

def test_4col_thm3_rl_exact():
    rng = random.Random(505)
    ok_cnt = 0
    trials = 40
    for t in range(trials):
        n = 8
        col = [i % 4 for i in range(n)]
        out = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if col[i] == col[j]: continue
                if t < 20: # K_{2,2,2,2}
                    if rng.random() < 0.5: out[i] |= (1 << j)
                    else: out[j] |= (1 << i)
                else:
                    r = rng.random()
                    if r < 0.42: out[i] |= (1 << j)
                    elif r < 0.84: out[j] |= (1 << i)
        qks = all_qks(n, out)
        cov_to_q = {closed_out(out, q): q for q in qks}
        covs = sorted(cov_to_q.keys(), key=lambda m: -m.bit_count())
        found = False
        for c in range(4):
            C = sum(1 << v for v in range(n) if col[v] == c)
            A = closed_out(out, C)
            R = ((1 << n) - 1) & ~A
            k, outR, n2o = induced(n, out, R)
            colR = [col[v] if col[v] < c else col[v] - 1 for v in n2o]
            dr_q = thm3_3col_dh_py(k, outR, colR)
            assign = [0] * n
            for i in range(k):
                r = n2o[i]
                qr = sum(1 << n2o[j] for j in range(k) if (dr_q[i] >> j) & 1)
                open_out_qr = closed_out(out, qr) & ~qr
                assign[r] = qr | (C & ~open_out_qr)
            a_verts = [v for v in range(n) if (A >> v) & 1]
            domA = []
            for x in a_verts:
                req = (1 << x)
                for r in n2o:
                    if not ((closed_out(out, assign[r]) >> x) & 1):
                        req |= (1 << r)
                domA.append([m for m in covs if (m & req) == req])
            if any(not d for d in domA): continue
            ch = [0] * len(a_verts)
            def bt(idx):
                if idx == len(a_verts): return True
                x = a_verts[idx]
                for m in domA[idx]:
                    if all(((m >> a_verts[j]) & 1) or ((ch[j] >> x) & 1) for j in range(idx)):
                        ch[idx] = m
                        if bt(idx + 1): return True
                return False
            if bt(0):
                for idx, x in enumerate(a_verts):
                    assign[x] = cov_to_q[ch[idx]]
                cov_v = verify_dh(n, out, assign)
                verify_qlqk_exact(n, cov_v, rng, 3)
                found = True
                break
        assert found
        ok_cnt += 1
    print(f"[PASS] 4-Colorable Theorem 3 Color-Class Reverse-Lifting DH: {ok_cnt}/{trials} exact DH + 120 exact Fraction QLQK checks PASS.")

if __name__ == "__main__":
    test_theorem1_reverse_lifting()
    test_theorem2_refutation_c9()
    test_theorem3_blocker_lemmas()
    test_h10_star()
    test_4col_thm3_rl_exact()
    print("ALL VERIFICATIONS PASSED!")
