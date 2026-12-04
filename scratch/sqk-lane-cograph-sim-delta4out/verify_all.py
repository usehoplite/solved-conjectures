#!/usr/bin/env python3
"""
Exact integer / Fraction verification for Lane 105:
  Suite 1: Target 1A — Unconditional Sim(H) for Source-Free Complete Multipartite Digraphs
           (Depth-2 Cographs, digons allowed) & Disjoint Union Lifting.
  Suite 2: Target 1B — Blocked-Universal Lifting & S_ok-LP Completion for alpha(D) <= 2
           (exact Fraction certificates on G6_Bip_NoQK_A and G6_Bip_NoQK_B).
  Suite 3: Target 2  — Exact Refutation of Clow t=1 at Delta^+(D) = 4 (digons: n=9 K_3<->+2diglf;
           oriented: n=18 C_3[I_2]+2partner & n=24 bipartite C_4[I_2]+2partner; infinite families;
           argmin(|S|-d+) refutation; t2_arc closures).
"""
import random
from fractions import Fraction

# ---------- Exact Simplex LP over Fraction ----------
def solve_lp_exact(A, b, c):
    """Maximize c^T x s.t. A x <= b, x >= 0 using exact Fraction two-phase simplex."""
    m = len(b)
    n = len(c)
    T = [[Fraction(0)] * (n + 2) for _ in range(m + 2)]
    for i in range(m):
        for j in range(n):
            T[i][j] = Fraction(A[i][j])
        T[i][n] = Fraction(-1)
        T[i][n + 1] = Fraction(b[i])
    for j in range(n):
        T[m][j] = -Fraction(c[j])
    T[m + 1][n] = Fraction(1)
    B = [n + i for i in range(m)]
    N = list(range(n)) + [-1]

    def pivot(r, s):
        inv = Fraction(1) / T[r][s]
        for i in range(m + 2):
            if i != r and T[i][s] != 0:
                f = T[i][s] * inv
                for j in range(n + 2):
                    if j != s:
                        T[i][j] -= f * T[r][j]
                T[i][s] = -f
        for j in range(n + 2):
            if j != s:
                T[r][j] *= inv
        T[r][s] = inv
        B[r], N[s] = N[s], B[r]

    def simplex(phase):
        x = m + 1 if phase == 1 else m
        while True:
            s = -1
            for j in range(n + 1):
                if phase == 2 and N[j] == -1:
                    continue
                if s == -1 or T[x][j] < T[x][s] or (T[x][j] == T[x][s] and N[j] < N[s]):
                    s = j
            if T[x][s] >= 0:
                return True
            r = -1
            for i in range(m):
                if T[i][s] <= 0:
                    continue
                ratio = T[i][n + 1] / T[i][s]
                if r == -1:
                    r = i
                else:
                    best_ratio = T[r][n + 1] / T[r][s]
                    if ratio < best_ratio or (ratio == best_ratio and B[i] < B[r]):
                        r = i
            if r == -1:
                return False
            pivot(r, s)

    r = min(range(m), key=lambda i: T[i][n + 1])
    if T[r][n + 1] < 0:
        pivot(r, n)
        if not simplex(1) or T[m + 1][n + 1] < 0:
            return False, None, None
        for i in range(m):
            if B[i] == -1:
                s = min(range(n + 1), key=lambda j: (T[i][j], N[j]))
                pivot(i, s)
    if not simplex(2):
        return False, None, None
    x = [Fraction(0)] * n
    for i in range(m):
        if B[i] < n:
            x[B[i]] = T[i][n + 1]
    return True, T[m][n + 1], x

# ---------- Digraph helpers ----------
def n1_mask(out, q_mask):
    n1 = q_mask
    n = len(out)
    for u in range(n):
        if (q_mask >> u) & 1:
            n1 |= out[u]
    return n1

def is_qk(out, q_mask):
    n = len(out)
    full = (1 << n) - 1
    if q_mask == 0:
        return False
    for u in range(n):
        if (q_mask >> u) & 1:
            if out[u] & q_mask:
                return False
    n1 = n1_mask(out, q_mask)
    n2 = n1
    for u in range(n):
        if (n1 >> u) & 1:
            n2 |= out[u]
    return n2 == full

def is_source_free(out):
    n = len(out)
    has_in = 0
    for u in range(n):
        has_in |= out[u]
    return has_in == (1 << n) - 1

def verify_sim_distribution(out, dist):
    n = len(out)
    assert sum(p for _, p in dist) == 1, "Probabilities do not sum to 1"
    assert all(p >= 0 for _, p in dist), "Negative probability"
    exp_size = Fraction(0)
    cov = [Fraction(0)] * n
    for q, p in dist:
        assert is_qk(out, q), f"Mask {q} is not a QK"
        exp_size += p * q.bit_count()
        n1 = n1_mask(out, q)
        for v in range(n):
            if (n1 >> v) & 1:
                cov[v] += p
    assert exp_size <= Fraction(n, 2), f"FSQK violated: E[|Q|]={exp_size} > {Fraction(n,2)}"
    assert min(cov) >= Fraction(1, 2), f"WLQK violated: min_cov={min(cov)} < 1/2"
    return exp_size, min(cov)

# ---------- Suite 1: Complete Multipartite Sim(H) ----------
def constructive_cm_sim(out, parts):
    n = len(out)
    assert is_source_free(out)
    pmasks = [sum(1 << v for v in P) for P in parts]
    parts_sorted = sorted(parts, key=len, reverse=True)
    A1 = parts_sorted[0]
    B = [v for P in parts_sorted[1:] for v in P]

    if 2 * len(A1) > n:
        B0 = [b for b in B if not any(((out[a] >> b) & 1) for a in A1)]
        if len(B0) == 0:
            Q0 = set()
            for b in B:
                for a in A1:
                    if (out[a] >> b) & 1:
                        Q0.add(a)
                        break
            rem = [a for a in A1 if a not in Q0]
            X1 = rem[:len(rem) // 2]
            X2 = rem[len(rem) // 2:]
            Q1 = sum(1 << v for v in (Q0 | set(X1)))
            Q2 = sum(1 << v for v in (Q0 | set(X2)))
            return [(Q1, Fraction(1, 2)), (Q2, Fraction(1, 2))]

    part_qks = [m for m in pmasks if is_qk(out, m)]
    k = len(part_qks)
    assert k >= 1
    A_lp = [[Fraction(0)] * (k + 1) for _ in range(n + 2)]
    b_lp = [Fraction(0)] * (n + 2)
    c_lp = [Fraction(0)] * (k + 1)
    c_lp[k] = Fraction(1)
    for j in range(k):
        A_lp[0][j] = Fraction(1)
        A_lp[1][j] = Fraction(-1)
    b_lp[0] = Fraction(1)
    b_lp[1] = Fraction(-1)
    for v in range(n):
        A_lp[2 + v][k] = Fraction(1)
        for j in range(k):
            if (n1_mask(out, part_qks[j]) >> v) & 1:
                A_lp[2 + v][j] = Fraction(-1)
    ok, val, x = solve_lp_exact(A_lp, b_lp, c_lp)
    assert ok and val >= Fraction(1, 2), f"Part-QK WLQK failed: val={val}"
    return [(part_qks[j], x[j]) for j in range(k) if x[j] > 0]

def run_suite1():
    out1 = [0] * 10
    out1[8] |= (1 << 9)
    for a in range(4):
        out1[a] |= (1 << 8)
        out1[9] |= (1 << a)
    for a in range(4, 8):
        out1[8] |= (1 << a)
        out1[a] |= (1 << 9)
    dist1 = constructive_cm_sim(out1, [list(range(8)), [8], [9]])
    e1, c1 = verify_sim_distribution(out1, dist1)
    assert e1 == Fraction(9, 2) and c1 == Fraction(1, 2)

    out2 = [0] * 9
    out2[6] |= (1 << 7) | (1 << 0) | (1 << 1)
    out2[7] |= (1 << 8) | (1 << 2) | (1 << 3)
    out2[8] |= (1 << 6) | (1 << 4) | (1 << 5)
    for a in range(6):
        for b in (6, 7, 8):
            if not ((out2[b] >> a) & 1):
                out2[a] |= (1 << b)
    for b in (6, 7, 8):
        assert not is_qk(out2, 1 << b)
    dist2 = constructive_cm_sim(out2, [list(range(6)), [6], [7], [8]])
    e2, c2 = verify_sim_distribution(out2, dist2)
    assert e2 <= Fraction(9, 2) and c2 >= Fraction(1, 2)

    out_c3 = [1 << 1, 1 << 2, 1 << 0]
    dist_c3 = [(1 << 0, Fraction(1, 3)), (1 << 1, Fraction(1, 3)), (1 << 2, Fraction(1, 3))]
    verify_sim_distribution(out_c3, dist_c3)
    out_u = out2 + [m << 9 for m in out_c3]
    dist_u = [(q1 | (q2 << 9), p1 * p2) for q1, p1 in dist2 for q2, p2 in dist_c3]
    eu, cu = verify_sim_distribution(out_u, dist_u)
    assert eu <= Fraction(6) and cu >= Fraction(1, 2)

    rng = random.Random(20261204)
    checked = 0
    for dig in (False, True):
        for _ in range(60):
            k = rng.randint(2, 4)
            sizes = [rng.randint(1, 4) for _ in range(k)]
            n = sum(sizes)
            parts = []
            off = 0
            for sz in sizes:
                parts.append(list(range(off, off + sz)))
                off += sz
            out = [0] * n
            for i in range(k):
                for j in range(i + 1, k):
                    for u in parts[i]:
                        for v in parts[j]:
                            if dig and rng.randint(0, 4) == 0:
                                out[u] |= (1 << v); out[v] |= (1 << u)
                            elif rng.randint(0, 1) == 0:
                                out[u] |= (1 << v)
                            else:
                                out[v] |= (1 << u)
            if not is_source_free(out):
                continue
            dist = constructive_cm_sim(out, parts)
            verify_sim_distribution(out, dist)
            checked += 1
    print(f"[PASS] Suite 1: Complete Multipartite Sim(H) exact proof verified (K_{{8,1,1}} E={e1}, min={c1}; K_{{6,1,1,1}} E={e2}, min={c2}; disjoint union E={eu}; {checked}/{checked} random ori+dig)")

# ---------- Suite 2: alpha(D) <= 2 Blocked-Universal Lifting & S_ok-LP ----------
def solve_alpha2_Sok_exact(out):
    n = len(out)
    full = (1 << n) - 1
    adj = [0] * n
    reach2 = [0] * n
    for i in range(n):
        for j in range(n):
            if ((out[i] >> j) & 1) or ((out[j] >> i) & 1):
                adj[i] |= (1 << j)
        n1 = (1 << i) | out[i]
        n2 = n1
        for u in range(n):
            if (n1 >> u) & 1:
                n2 |= out[u]
        reach2[i] = n2

    S_ok = []
    local_dists = {}
    for u in range(n):
        Mu = [v for v in range(n) if v != u and not ((adj[u] >> v) & 1)]
        if reach2[u] == full and len(Mu) == 0:
            S_ok.append(u)
            local_dists[u] = [(1 << u, Fraction(1))]
            continue
        Mqk = [v for v in Mu if (reach2[u] | reach2[v]) == full]
        if not Mqk:
            continue
        k = len(Mqk)
        m = len(Mu)
        A = [[Fraction(0)] * (k + 1) for _ in range(m + 2)]
        b = [Fraction(0)] * (m + 2)
        c = [Fraction(0)] * (k + 1)
        c[k] = Fraction(1)
        for j in range(k):
            A[0][j] = Fraction(1); A[1][j] = Fraction(-1)
        b[0] = Fraction(1); b[1] = Fraction(-1)
        for i, v in enumerate(Mu):
            A[2 + i][k] = Fraction(1)
            for j, w in enumerate(Mqk):
                if w == v or ((out[w] >> v) & 1):
                    A[2 + i][j] = Fraction(-1)
        ok, val, x = solve_lp_exact(A, b, c)
        if ok and val >= Fraction(1, 2):
            S_ok.append(u)
            local_dists[u] = [((1 << u) | (1 << Mqk[j]), x[j]) for j in range(k) if x[j] > 0]

    k = len(S_ok)
    A = [[Fraction(0)] * (k + 1) for _ in range(n + 2)]
    b = [Fraction(0)] * (n + 2)
    c = [Fraction(0)] * (k + 1)
    c[k] = Fraction(1)
    for j in range(k):
        A[0][j] = Fraction(1); A[1][j] = Fraction(-1)
    b[0] = Fraction(1); b[1] = Fraction(-1)
    for v in range(n):
        A[2 + v][k] = Fraction(1)
        for j, u in enumerate(S_ok):
            if u == v or ((out[u] >> v) & 1):
                coeff = Fraction(1)
            elif not ((out[v] >> u) & 1):
                coeff = Fraction(1, 2)
            else:
                coeff = Fraction(0)
            A[2 + v][j] = -coeff
    ok, val, p = solve_lp_exact(A, b, c)
    assert ok and val >= Fraction(1, 2)
    q_probs = {}
    for j, u in enumerate(S_ok):
        if p[j] == 0:
            continue
        for qm, qp in local_dists[u]:
            q_probs[qm] = q_probs.get(qm, Fraction(0)) + p[j] * qp
    return S_ok, val, list(q_probs.items())

def run_suite2():
    GA = [12, 57, 2, 36, 9, 17]
    GB = [32, 1, 24, 16, 34, 6]

    n = 6
    adj0 = sum(1 << j for j in range(n) if ((GA[0] >> j) & 1) or ((GA[j] >> 0) & 1))
    assert adj0 == ((1 << n) - 1) ^ (1 << 0), "M(0) != empty"
    n1_0 = (1 << 0) | GA[0]
    n2_0 = n1_0
    for u in range(n):
        if (n1_0 >> u) & 1:
            n2_0 |= GA[u]
    B0 = [v for v in range(n) if not ((n2_0 >> v) & 1)]
    assert B0 == [4]
    in0 = {0} | {u for u in range(n) if (GA[u] >> 0) & 1}
    in4 = {4} | {u for u in range(n) if (GA[u] >> 4) & 1}
    assert in4.issubset(in0), "N^-[4] not subset of N^-[0]"

    SA, valA, distA = solve_alpha2_Sok_exact(GA)
    eA, cA = verify_sim_distribution(GA, distA)
    assert SA == [1, 2, 3, 4, 5] and valA == Fraction(7, 12) and cA >= Fraction(7, 12)

    SB, valB, distB = solve_alpha2_Sok_exact(GB)
    eB, cB = verify_sim_distribution(GB, distB)
    assert SB == [0, 1, 2, 3, 5] and valB == Fraction(37, 66) and cB >= Fraction(37, 66)

    print(f"[PASS] Suite 2: alpha(D)<=2 Blocked-Universal Lifting (GA: N^-[4]<=N^-[0]) & S_ok-LP exact certificates (GA: val={valA}, min_cov={cA}, E={eA}; GB: val={valB}, min_cov={cB}, E={eB})")

# ---------- Suite 3: Clow t=1 Refutations & t<=2 at Delta^+(D) = 4 ----------
def eval_clow_exact(out):
    n = len(out)
    inn = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1:
                inn[v] |= (1 << u)
    assert all(out[v] != 0 and inn[v] != 0 for v in range(n))
    dmax_out = max(out[v].bit_count() for v in range(n))
    dmax_in = max(inn[v].bit_count() for v in range(n))

    t1_list = []
    sd_list = []
    for v in range(n):
        np = (1 << v) | out[v]
        S = 0
        for u in range(n):
            if not ((np >> u) & 1) and (inn[u] & ~np) == 0:
                S |= (1 << u)
        nps = 0
        for s in range(n):
            if (S >> s) & 1:
                nps |= out[s]
        U = np | S | nps
        a = 0 if ((nps >> v) & 1) else 1
        m = U.bit_count() - 2 * (S.bit_count() + a)
        t1_list.append(m)
        sd_list.append(S.bit_count() - out[v].bit_count())

    best_t2_is = -10**9
    best_t2_arc = -10**9
    for u in range(n):
        for v in range(u + 1, n):
            uv = (out[u] >> v) & 1
            vu = (out[v] >> u) & 1
            np = (1 << u) | (1 << v) | out[u] | out[v]
            S = 0
            for w in range(n):
                if not ((np >> w) & 1) and (inn[w] & ~np) == 0:
                    S |= (1 << w)
            nps = 0
            for s in range(n):
                if (S >> s) & 1:
                    nps |= out[s]
            U = np | S | nps
            sc = S.bit_count()
            uc = U.bit_count()
            if not uv and not vu:
                a = (0 if ((nps >> u) & 1) else 1) + (0 if ((nps >> v) & 1) else 1)
                best_t2_is = max(best_t2_is, uc - 2 * (sc + a))
            else:
                a = 0 if (((nps >> u) & 1) and ((nps >> v) & 1)) else 1
                best_t2_arc = max(best_t2_arc, uc - 2 * (sc + a))
    min_sd = min(sd_list)
    worst_argmin_sd = min(t1_list[v] for v in range(n) if sd_list[v] == min_sd)
    return dmax_out, dmax_in, max(t1_list), min(t1_list), best_t2_is, best_t2_arc, worst_argmin_sd

def build_Ck_diglf(k):
    n = 3 * k
    out = [0] * n
    for i in range(k):
        out[i] |= (1 << ((i + 1) % k)) | (1 << ((i - 1) % k))
        for l in range(2):
            lf = k + 2 * i + l
            out[i] |= (1 << lf)
            out[lf] |= (1 << i)
    return out

def build_Ck_I2_2partner(k, mode=0):
    r, m = 2, 2
    n = k * r * (1 + m)
    out = [0] * n
    core = lambda i, a: i * r + a
    leaf = lambda i, a, l: k * r + (i * r + a) * m + l
    for i in range(k):
        ni = (i + 1) % k
        n2 = (i + 2) % k
        for a in range(r):
            for b in range(r):
                out[core(i, a)] |= (1 << core(ni, b))
            for l in range(m):
                out[core(i, a)] |= (1 << leaf(i, a, l))
                if mode == 0:
                    out[leaf(i, a, l)] |= (1 << core(i, 1 - a))
                else:
                    out[leaf(i, a, l)] |= (1 << core(n2, a))
    return out

def run_suite3():
    for k in (3, 4, 5, 6):
        out = build_Ck_diglf(k)
        dpo, dmi, max_t1, min_t1, t2i, t2a, _ = eval_clow_exact(out)
        assert dpo == 4 and dmi == 4
        assert max_t1 == -1 and min_t1 == -1, f"k={k}: t1={max_t1}"
        if k == 3:
            assert t2i == -1 and t2a == 3
        elif k >= 5:
            assert t2i == -1 and t2a == 2
        else:
            assert t2i == 0 and t2a == 2

    for k, exp_t2a in ((3, 2), (4, 1), (5, 1)):
        out = build_Ck_I2_2partner(k, mode=0)
        for u in range(len(out)):
            for v in range(len(out)):
                assert not (((out[u] >> v) & 1) and ((out[v] >> u) & 1))
        dpo, dmi, max_t1, min_t1, t2i, t2a, _ = eval_clow_exact(out)
        assert dpo == 4 and dmi == 4
        assert max_t1 == -1 and min_t1 == -1
        assert t2i == 0 and t2a == exp_t2a

    out_m1 = build_Ck_I2_2partner(3, mode=1)
    dpo, dmi, max_t1, min_t1, t2i, t2a, argmin_sd = eval_clow_exact(out_m1)
    assert dpo == 4 and max_t1 == 3 and argmin_sd == -1

    print("[PASS] Suite 3: Clow t=1 refuted at Delta^+=4 (digons: n=9 K_3<->+2diglf t1=t2_is=-1, t2_arc=+3 & C_k<->+2diglf; oriented: n=18 C_3[I_2]+2partner & n=24 bipartite C_4[I_2]+2partner t1=-1, t2_is=0, t2_arc=+2/+1; argmin(|S|-d+) refuted at n=18)")

if __name__ == "__main__":
    run_suite1()
    run_suite2()
    run_suite3()
    print("\nALL EXACT CHECKS PASSED (exit 0).")
