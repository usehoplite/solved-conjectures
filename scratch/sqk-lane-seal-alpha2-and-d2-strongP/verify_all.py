#!/usr/bin/env python3
"""
SQK Lane 171 — Exact integer / fractions.Fraction verification suite.
Verifies:
  Suite 1: Independent audit of Lane 167 (Thms 2.B, 2.C, 3.1, 3.2, 3.3).
  Suite 2: Target 2 — alpha(D)<=2 New Thms 2.1, 2.2 + exact Fraction witnesses
           (W7_break_B2, W7_break_BIstar, W8_tight_PB).
  Suite 3: Target 3 — Unconditional constructive Strong P(D) closure for ALL
           2-OKP, 2-acyclic, Delta^-<=2, Delta^+<=2 digraphs (arbitrary digons,
           sinks, non-SC with C_{2k+1}^{<->} SCCs) + Strong P(D) frontier refutations
           (P_7 for Delta^+<=3 / alpha=1, W11_a3_noStrongP for alpha=3).
"""

from fractions import Fraction
import itertools
import random
import sys


# ---------- Core Digraph Utilities ----------

def build_adj(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u].add(v)
        inn[v].add(u)
    return out, inn


def is_source_free(n, inn):
    return all(len(inn[v]) > 0 for v in range(n))


def reach1(out, S):
    r1 = set(S)
    for u in S:
        r1 |= out[u]
    return r1


def reach2(out, S):
    r1 = reach1(out, S)
    r2 = set(r1)
    for u in r1:
        r2 |= out[u]
    return r2


def is_indep(out, S):
    for u in S:
        for v in S:
            if v in out[u]:
                return False
    return True


def is_qk(n, out, S):
    return is_indep(out, S) and len(reach2(out, S)) == n


def alpha_le(n, out, inn, k):
    adj = [out[i] | inn[i] | {i} for i in range(n)]
    for comb in itertools.combinations(range(n), k + 1):
        ok = True
        for i in range(k + 1):
            for j in range(i + 1, k + 1):
                if comb[j] in adj[comb[i]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return False
    return True


def tarjan_sccs(n, out):
    """Return SCCs in reverse topological order, then reverse to topological order."""
    idx = 0
    indices = [-1] * n
    low = [0] * n
    on_stack = [False] * n
    stack = []
    sccs = []

    def dfs(v):
        nonlocal idx
        indices[v] = low[v] = idx
        idx += 1
        stack.append(v)
        on_stack[v] = True
        for w in out[v]:
            if indices[w] == -1:
                dfs(w)
                low[v] = min(low[v], low[w])
            elif on_stack[w]:
                low[v] = min(low[v], indices[w])
        if low[v] == indices[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in range(n):
        if indices[v] == -1:
            dfs(v)
    sccs.reverse()  # topological order: arcs go from earlier SCC to later SCC
    return sccs


def is_acyclic_subset(out, S):
    S = set(S)
    indeg = {u: 0 for u in S}
    for u in S:
        for v in out[u]:
            if v in S:
                indeg[v] += 1
    q = [u for u in S if indeg[u] == 0]
    vis = 0
    while q:
        u = q.pop()
        vis += 1
        for v in out[u]:
            if v in S:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return vis == len(S)


def find_out_kernel_okp(out, inn, S):
    """
    Construct an out-kernel of D[S] assuming every SCC of D[S] is either
    a singleton (acyclic) or symmetric (every maximal IS is an out-kernel),
    or general small-SCC fallback via backtracking.
    """
    S_list = sorted(S)
    if not S_list:
        return set()
    m = len(S_list)
    pos = {v: i for i, v in enumerate(S_list)}
    sub_out = [set() for _ in range(m)]
    for i, u in enumerate(S_list):
        for v in out[u]:
            if v in pos:
                sub_out[i].add(pos[v])
    sccs = tarjan_sccs(m, sub_out)
    K = set()
    covered = set()
    for comp in sccs:
        rem = [i for i in comp if i not in covered]
        if not rem:
            continue
        # Check if rem is symmetric (every arc is a digon)
        rem_set = set(rem)
        is_sym = True
        for u in rem:
            for v in sub_out[u]:
                if v in rem_set and u not in sub_out[v]:
                    is_sym = False
                    break
            if not is_sym:
                break
        if is_sym:
            # Any maximal independent set is an out-kernel
            kc = set()
            forb = set()
            for u in rem:
                if u not in forb:
                    kc.add(u)
                    forb.add(u)
                    forb |= (sub_out[u] & rem_set)
        else:
            # Backtrack for out-kernel of rem
            kc = None
            rem_adj = {u: (sub_out[u] & rem_set) for u in rem}
            rem_in = {u: set() for u in rem}
            for u in rem:
                for v in rem_adj[u]:
                    rem_in[v].add(u)

            def bt(idx, cur, forb, cov):
                nonlocal kc
                if kc is not None:
                    return
                if len(cov) == len(rem):
                    kc = set(cur)
                    return
                if idx == len(rem):
                    return
                u = rem[idx]
                if u not in forb:
                    bt(idx + 1, cur | {u}, forb | {u} | rem_adj[u] | rem_in[u], cov | {u} | rem_adj[u])
                bt(idx + 1, cur, forb, cov)

            bt(0, set(), set(), set())
            assert kc is not None, "Expected OKP subdigraph to have an out-kernel"
        K |= kc
        for u in kc:
            covered.add(u)
            covered |= sub_out[u]
    res = {S_list[i] for i in K}
    assert is_indep(out, res)
    assert set(S) <= reach1(out, res)
    return res


def two_set_lemma_22a_plus(n, out, inn, A1, A2):
    r"""
    12-line Shift + OKP-Pair construction (Two-Set Lemma 2.2a+).
    Returns (Q1, Q2) disjoint independent sets with:
      - Q1 2-reaches V
      - Q2 2-reaches V \ Src(D)
      - N^+[Q1] u N^+[Q2] = V.
    """
    A1, A2 = set(A1), set(A2)
    assert A1 | A2 == set(range(n)) and not (A1 & A2)

    # Step 1: Shift X = A2 \ N^+(A1) into A1
    Np_A1 = set()
    for u in A1:
        Np_A1 |= out[u]
    X = A2 - Np_A1
    tA1 = A1 | X
    tA2 = A2 - X

    # Step 2: Q1 = K_U u K_{W'}
    Np_tA2 = set()
    for u in tA2:
        Np_tA2 |= out[u]
    U = tA1 - Np_tA2
    KU = find_out_kernel_okp(out, inn, U)
    Np_KU = set()
    for u in KU:
        Np_KU |= out[u]
    Wp = tA2 - Np_KU
    KWp = find_out_kernel_okp(out, inn, Wp)
    Q1 = KU | KWp

    # Step 3: Q2 = K_{Y0} u K_{B1'}
    B1 = tA1 - KU
    Y = tA2 - KWp
    Np_B1 = set()
    for u in B1:
        Np_B1 |= out[u]
    Y0 = Y - Np_B1
    KY0 = find_out_kernel_okp(out, inn, Y0)
    Np_KY0 = set()
    for u in KY0:
        Np_KY0 |= out[u]
    B1p = B1 - Np_KY0
    KB1p = find_out_kernel_okp(out, inn, B1p)
    Q2 = KY0 | KB1p

    # Verify all claims
    assert not (Q1 & Q2)
    assert is_indep(out, Q1) and is_indep(out, Q2)
    assert reach2(out, Q1) == set(range(n))
    src = {v for v in range(n) if len(inn[v]) == 0}
    assert (set(range(n)) - src) <= reach2(out, Q2)
    assert (reach1(out, Q1) | reach1(out, Q2)) == set(range(n))
    return Q1, Q2


def is_bidirected_odd_cycle(comp, out):
    k = len(comp)
    if k < 3 or k % 2 == 0:
        return False
    cs = set(comp)
    for u in comp:
        nbrs = out[u] & cs
        if len(nbrs) != 2:
            return False
        for v in nbrs:
            if u not in out[v]:
                return False
    # Since comp is strongly connected and 2-regular symmetric, it is C_k^{<->}
    return True


def find_2okp_partition_delta2(n, out, inn):
    """
    Construct a 2-OKP partition (A1, A2) for ANY digraph with Delta^-(D) <= 2
    or Delta^+(D) <= 2 by decomposing into SCCs:
      - If SCC is C_{2k+1}^{<->}: put entire SCC in A1 (1-OKP).
      - Otherwise: 2-acyclic coloring (guaranteed by Dichromatic Brooks).
    """
    sccs = tarjan_sccs(n, out)
    A1, A2 = set(), set()
    for comp in sccs:
        if len(comp) == 1:
            A1.add(comp[0])
            continue
        if is_bidirected_odd_cycle(comp, out):
            A1 |= set(comp)
            continue
        # Find a 2-acyclic coloring of D[comp]
        # Fast randomized + exact backtracking fallback
        m = len(comp)
        found = None
        # Greedy peeling if there exists v with d^- <= 1 or d^+ <= 1 inside comp
        cs = set(comp)
        order = []
        rem = set(comp)
        while rem:
            pick = None
            for v in rem:
                din = sum(1 for u in inn[v] if u in rem)
                dout = sum(1 for u in out[v] if u in rem)
                if din <= 1 or dout <= 1:
                    pick = (v, din <= 1)
                    break
            if pick is None:
                break
            order.append(pick)
            rem.remove(pick[0])
        if not rem:
            c1, c2 = set(), set()
            for v, use_in in reversed(order):
                nbrs = (inn[v] if use_in else out[v]) & (c1 | c2)
                if not (nbrs & c1):
                    c1.add(v)
                else:
                    c2.add(v)
            assert is_acyclic_subset(out, c1) and is_acyclic_subset(out, c2)
            found = (c1, c2)
        else:
            # 2-regular SC core (not C_{2k+1}^{<->}): exact search (m <= 16)
            rem_list = sorted(rem)
            rng = random.Random(42 + m)
            for _ in range(500):
                c1 = {v for v in rem_list if rng.getrandbits(1)}
                c2 = rem - c1
                if is_acyclic_subset(out, c1) and is_acyclic_subset(out, c2):
                    found = (c1, c2)
                    break
            if found is None:
                for mask in range(1 << (len(rem_list) - 1)):
                    c1 = {rem_list[i] for i in range(len(rem_list)) if (mask >> i) & 1}
                    c2 = rem - c1
                    if is_acyclic_subset(out, c1) and is_acyclic_subset(out, c2):
                        found = (c1, c2)
                        break
            assert found is not None, f"Failed to 2-acyclic color non-odd-cycle SCC of size {len(rem)}"
            c1, c2 = set(found[0]), set(found[1])
            for v, use_in in reversed(order):
                nbrs = (inn[v] if use_in else out[v]) & (c1 | c2)
                if not (nbrs & c1):
                    c1.add(v)
                else:
                    c2.add(v)
            assert is_acyclic_subset(out, c1) and is_acyclic_subset(out, c2)
            found = (c1, c2)
        A1 |= found[0]
        A2 |= found[1]
    return A1, A2


def all_qks_alpha2(n, out, inn):
    qks = []
    for i in range(n):
        if is_qk(n, out, {i}):
            qks.append((i,))
    for i in range(n):
        for j in range(i + 1, n):
            if j not in out[i] and i not in out[j]:
                if is_qk(n, out, {i, j}):
                    qks.append((i, j))
    return qks


# ---------- Suite 1: Independent Audit of Lane 167 ----------

def run_suite_1():
    print("=== Suite 1: Independent Audit of Lane 167 (sc_28aa9e17b5566744e6feafd6e68e0a2c548c6b7b36ce5b190d8464fbdbf7e25f) ===")
    rng = random.Random(167171)

    # 1.1 Thm 2.B: non-semicomplete 1-QK-only H_3 and SC H_5
    H3_arcs = [(0, 1), (0, 2)]
    out3, inn3 = build_adj(3, H3_arcs)
    qks3 = all_qks_alpha2(3, out3, inn3)
    assert qks3 == [(0,)], f"H3 QKs={qks3}"
    # SC H5: only non-adj pair is {1,2}; {1,2} -> 3 -> 0 -> 4 so dist({1,2}, 4) = 3!
    H5_arcs = [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (3, 0), (4, 1), (4, 2), (4, 3)]
    out5, inn5 = build_adj(5, H5_arcs)
    assert len(tarjan_sccs(5, out5)) == 1  # strongly connected
    assert 2 not in out5[1] and 1 not in out5[2]  # non-semicomplete
    qks5 = all_qks_alpha2(5, out5, inn5)
    assert all(len(q) == 1 for q in qks5) and len(qks5) >= 1
    assert not is_qk(5, out5, {1, 2})
    print(f"  [PASS] Thm 2.B: H_3 (1-QK-only non-SC) & SC H_5 (1-QK-only non-semicomplete, QKs={qks5})")

    # 1.2 Thm 2.C: 3-line source-SCC reduction verified on 50 reducible digraphs (digons, sinks, zero weights)
    scc_checks = 0
    for _ in range(50):
        n1, n2 = rng.randint(3, 5), rng.randint(3, 5)
        n = n1 + n2
        arcs = []
        # Source SCC C = 0..n1-1 (directed cycle + random arcs/digons)
        for i in range(n1):
            arcs.append((i, (i + 1) % n1))
        for i in range(n1):
            for j in range(n1):
                if i != j and rng.random() < 0.3:
                    arcs.append((i, j))
        # Rest n1..n-1 (arbitrary, including sinks)
        for i in range(n1, n):
            for j in range(n1, n):
                if i != j and rng.random() < 0.35:
                    arcs.append((i, j))
        # Forward arcs only from C to Rest
        for i in range(n1):
            for j in range(n1, n):
                if rng.random() < 0.3:
                    arcs.append((i, j))
        arcs = list(set(arcs))
        out, inn = build_adj(n, arcs)
        w = [Fraction(rng.randint(0, 5)) for _ in range(n)]
        if sum(w) == 0:
            w[0] = Fraction(1)
        # Find best QK on C
        C = set(range(n1))
        sub_out = [out[i] & C for i in range(n1)]
        best_QC = None
        best_wC = Fraction(-1)
        for mask in range(1, 1 << n1):
            S = {i for i in range(n1) if (mask >> i) & 1}
            if is_qk(n1, sub_out, S):
                cov = sum(w[v] for v in reach1(sub_out, S))
                if cov > best_wC:
                    best_wC, best_QC = cov, S
        if best_wC * 2 >= sum(w[i] for i in C):
            U = C | reach1(out, best_QC)
            rem = sorted(set(range(n)) - U)
            if not rem:
                Q = best_QC
            else:
                pos = {v: i for i, v in enumerate(rem)}
                rem_out = [{pos[v] for v in out[u] if v in pos} for u in rem]
                best_QR, best_wR = None, Fraction(-1)
                for mask in range(1, 1 << len(rem)):
                    S = {i for i in range(len(rem)) if (mask >> i) & 1}
                    if is_qk(len(rem), rem_out, S):
                        cov = sum(w[rem[v]] for v in reach1(rem_out, S))
                        if cov > best_wR:
                            best_wR, best_QR = cov, {rem[i] for i in S}
                if best_wR * 2 < sum(w[v] for v in rem):
                    continue
                Q = best_QC | best_QR
            assert is_qk(n, out, Q)
            assert sum(w[v] for v in reach1(out, Q)) * 2 >= sum(w)
            scc_checks += 1
    assert scc_checks >= 40
    print(f"  [PASS] Thm 2.C: 3-line Source-SCC Reduction verified constructively ({scc_checks} exact Fraction checks)")

    # 1.3 Thm 3.1: Out-Neighborhood Avoidance (even without source-freeness, digons & sinks)
    oa_checks = 0
    for _ in range(100):
        n = rng.randint(3, 9)
        arcs = [(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < 0.35]
        out, inn = build_adj(n, arcs)
        for v in range(n):
            # Construct Q avoiding N^+(v) via R = D - N^+[v]
            R = sorted(set(range(n)) - reach1(out, {v}))
            if not R:
                Q = {v}
            else:
                pos = {u: i for i, u in enumerate(R)}
                r_out = [{pos[u] for u in out[x] if u in pos} for x in R]
                # Find any QK of R
                QR = None
                for mask in range(1, 1 << len(R)):
                    S = {i for i in range(len(R)) if (mask >> i) & 1}
                    if is_qk(len(R), r_out, S):
                        QR = {R[i] for i in S}
                        break
                assert QR is not None
                Q = QR if (QR & inn[v]) else (QR | {v})
            assert is_qk(n, out, Q) and not (Q & out[v])
            oa_checks += 1
    print(f"  [PASS] Thm 3.1: Out-Neighborhood Avoidance verified ({oa_checks} vertex checks, digons/sinks/sources)")

    # 1.4 Thm 3.2: 6-line Sink-Deletion Preservation of Strong P(D) + D_0^+ equivalence
    sd_checks = 0
    while sd_checks < 60:
        # Build a 2-acyclic source-free core D0, get Strong P(D0), then add random sinks & verify lift
        n0 = rng.randint(3, 7)
        a1_sz = rng.randint(1, n0 - 1)
        arcs = []
        for i in range(a1_sz):
            for j in range(i + 1, a1_sz):
                if rng.random() < 0.4:
                    arcs.append((i, j))
        for i in range(a1_sz, n0):
            for j in range(i + 1, n0):
                if rng.random() < 0.4:
                    arcs.append((i, j))
        for i in range(a1_sz):
            for j in range(a1_sz, n0):
                if rng.random() < 0.45:
                    arcs.append((i, j))
                if rng.random() < 0.45:
                    arcs.append((j, i))
        out0, inn0 = build_adj(n0, arcs)
        if not is_source_free(n0, inn0):
            continue
        Q1, Q2 = two_set_lemma_22a_plus(n0, out0, inn0, range(a1_sz), range(a1_sz, n0))
        # Attach k sinks (including full D_0^+ case when k == n0)
        k = n0 if sd_checks % 2 == 0 else rng.randint(1, 5)
        n = n0 + k
        arcs_ext = list(arcs)
        for z in range(n0, n):
            if k == n0 and sd_checks % 2 == 0:
                arcs_ext.append((z - n0, z))  # exact pendant sink D_0^+
            else:
                parents = rng.sample(range(n0), rng.randint(1, min(3, n0)))
                for p in parents:
                    arcs_ext.append((p, z))
        out, inn = build_adj(n, arcs_ext)
        # Apply 6-line lift one sink at a time
        cur1, cur2 = set(Q1), set(Q2)
        for z in range(n0, n):
            # Find u in N^-(z) covered by cur1 or cur2
            u = next(iter(inn[z]))
            if u in reach1(out, cur1):
                if not (inn[z] & cur2):
                    cur2.add(z)
            else:
                assert u in reach1(out, cur2)
                if not (inn[z] & cur1):
                    cur1.add(z)
        assert not (cur1 & cur2)
        assert is_qk(n, out, cur1) and is_qk(n, out, cur2)
        assert (reach1(out, cur1) | reach1(out, cur2)) == set(range(n))
        # Verify reverse projection on D_0^+
        if k == n0 and sd_checks % 2 == 0:
            p1, p2 = cur1 & set(range(n0)), cur2 & set(range(n0))
            assert not (p1 & p2) and is_qk(n0, out0, p1) and is_qk(n0, out0, p2)
            assert (reach1(out0, p1) | reach1(out0, p2)) == set(range(n0))
        sd_checks += 1
    assert sd_checks >= 50
    print(f"  [PASS] Thm 3.2: 6-line Sink-Deletion Strong P(D) lift + D_0^+ equivalence ({sd_checks} checks)")

    # 1.5 Thm 3.3: Semicomplete + 3 Sinks (alpha <= 3, arbitrary digons) -> 2 Disjoint QKs
    t33_checks = 0
    for _ in range(120):
        nt = rng.randint(3, 8)
        n = nt + 3
        arcs = []
        for i in range(nt):
            for j in range(i + 1, nt):
                st = rng.randint(1, 3)  # 1: i->j, 2: j->i, 3: digon
                if st in (1, 3):
                    arcs.append((i, j))
                if st in (2, 3):
                    arcs.append((j, i))
        for i in range(nt):
            # At least 1 arc to Z = {nt, nt+1, nt+2} so alpha <= 3
            zs = rng.sample([nt, nt + 1, nt + 2], rng.randint(1, 3))
            for z in zs:
                arcs.append((i, z))
        out, inn = build_adj(n, arcs)
        if not is_source_free(n, inn):
            continue
        assert alpha_le(n, out, inn, 3)
        # Constructive proof check: find all kings of T
        T = set(range(nt))
        t_out = [out[i] & T for i in range(nt)]
        kings = [u for u in range(nt) if len(reach2(t_out, {u})) == nt]
        assert len(kings) >= 2
        Z = {nt, nt + 1, nt + 2}
        u1 = kings[0]
        Q1 = {u1} | (Z - reach2(out, {u1}))
        # Find disjoint Q(u2)
        found_Q2 = None
        for u2 in kings:
            if u2 == u1:
                continue
            Q2 = {u2} | (Z - reach2(out, {u2}))
            if not (Q1 & Q2):
                found_Q2 = Q2
                break
        assert found_Q2 is not None
        assert is_qk(n, out, Q1) and is_qk(n, out, found_Q2)
        t33_checks += 1
    assert t33_checks >= 80
    print(f"  [PASS] Thm 3.3: Semicomplete + 3 Sinks (alpha<=3, digons) 2-Disjoint-QKs ({t33_checks} checks)")


# ---------- Suite 2: Target 2 (alpha(D) <= 2 Plain WLQK >= 1/2) ----------

def eval_alpha2_exact(n, arcs, w_ints):
    out, inn = build_adj(n, arcs)
    assert alpha_le(n, out, inn, 2), "Not alpha <= 2!"
    w = [Fraction(x) for x in w_ints]
    W = sum(w)
    assert W > 0

    qk1 = [is_qk(n, out, {i}) for i in range(n)]
    ind2 = [[False] * n for _ in range(n)]
    qk2 = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if j not in out[i] and i not in out[j]:
                ind2[i][j] = ind2[j][i] = True
                if is_qk(n, out, {i, j}):
                    qk2[i][j] = qk2[j][i] = True

    def cov_w(S):
        return sum(w[v] for v in reach1(out, S))

    all_qks = [(i,) for i in range(n) if qk1[i]] + [
        (i, j) for i in range(n) for j in range(i + 1, n) if qk2[i][j]
    ]
    max_qk = max(cov_w(q) for q in all_qks)

    phi_qk = Fraction(0)
    vstar, best_psi = 0, Fraction(-1)
    for i in range(n):
        phi = cov_w({i})
        psi = cov_w({i})
        in_v = qk1[i]
        for j in range(n):
            if ind2[i][j]:
                psi += w[j] / 2
            if qk2[i][j]:
                phi += w[j] / 2
                in_v = True
        if in_v and phi > phi_qk:
            phi_qk = phi
        if psi > best_psi:
            best_psi, vstar = psi, i

    # Psi-maximizer I*
    Mv = [j for j in range(n) if ind2[vstar][j]]
    if Mv:
        ustar = max(Mv, key=lambda u: (sum(w[k] for k in reach1(out, {u}) if k in Mv),
                                       sum(1 for k in reach1(out, {u}) if k in Mv)))
        Istar_psi = {vstar, ustar}
    else:
        Istar_psi = {vstar}

    def best_qk_in_B(I):
        B = set(range(n)) - reach2(out, I)
        if not B:
            return Fraction(0)
        best = Fraction(0)
        for q in all_qks:
            if set(q) <= B:
                best = max(best, cov_w(q))
        return best

    b12 = Fraction(0)
    b2 = Fraction(0)
    for i in range(n):
        if not qk1[i]:
            b12 = max(b12, best_qk_in_B({i}))
    for i in range(n):
        for j in range(i + 1, n):
            if ind2[i][j] and not qk2[i][j]:
                val = best_qk_in_B({i, j})
                b12 = max(b12, val)
                b2 = max(b2, val)
    b_istar = best_qk_in_B(Istar_psi)
    return {
        "W": W,
        "phi_qk": phi_qk / W,
        "b12": b12 / W,
        "b2": b2 / W,
        "b_istar": b_istar / W,
        "max_qk": max_qk / W,
    }


def run_suite_2():
    print("=== Suite 2: Target 2 — alpha(D) <= 2 Plain WLQK >= 1/2 ===")
    rng = random.Random(2026171)

    # 2.1 Verify New Thm 2.1 (Lex-Max Heavy-IS Semicomplete-B(I*)) & New Thm 2.2 (Non-V_QK In-Dom)
    lex_checks = 0
    nonqk_lex = 0
    non_vqk_checks = 0
    for trial in range(300):
        if trial < 100:
            # Planted non-QK lex-max I* instances:
            # I0 (size 1 or 2) -> Np (semicomplete, size 3..4 containing a heavy 3-cycle C3),
            # B0 (semicomplete, size 1..3) with NO arcs from I0 u Np to B0,
            # B0 -> I0 (all arcs) and NO arcs from B0 to C3.
            # Then alpha(D) <= 2, I* = I0 is lex-max (covers all of C3, weight ~150),
            # and B(I*) = B0 != empty!
            b_sz = rng.randint(1, 3)
            i_sz = rng.randint(1, 2)
            np_sz = rng.randint(3, 4)
            n = i_sz + np_sz + b_sz
            I0 = list(range(i_sz))
            Np = list(range(i_sz, i_sz + np_sz))
            B0 = list(range(i_sz + np_sz, n))
            arcs = set()
            for u in I0:
                for v in Np:
                    arcs.add((u, v))
            # Directed 3-cycle on first 3 vertices of Np (no digons on C3)
            c0, c1, c2 = Np[0], Np[1], Np[2]
            arcs.add((c0, c1))
            arcs.add((c1, c2))
            arcs.add((c2, c0))
            # Connect remaining Np vertex (if any) to C3 randomly as semicomplete
            for extra in Np[3:]:
                for c in (c0, c1, c2):
                    st = rng.randint(1, 3)
                    if st in (1, 3):
                        arcs.add((extra, c))
                    if st in (2, 3):
                        arcs.add((c, extra))
            # Make B0 semicomplete
            for a in range(len(B0)):
                for b in range(a + 1, len(B0)):
                    st = rng.randint(1, 3)
                    if st in (1, 3):
                        arcs.add((B0[a], B0[b]))
                    if st in (2, 3):
                        arcs.add((B0[b], B0[a]))
            # B0 -> I0 (all) and B0 -> Np[3:] (random)
            for b in B0:
                for u in I0:
                    arcs.add((b, u))
                for extra in Np[3:]:
                    if rng.random() < 0.5:
                        arcs.add((b, extra))
            w = [Fraction(50) if v in (c0, c1, c2) else Fraction(rng.randint(0, 2)) for v in range(n)]
        else:
            n = rng.randint(5, 9)
            # Build random alpha<=2 digraph (with digons & sinks)
            arcs = set()
            for i in range(n):
                for j in range(i + 1, n):
                    st = rng.randint(1, 3)
                    if st in (1, 3):
                        arcs.add((i, j))
                    if st in (2, 3):
                        arcs.add((j, i))
            for _ in range(n * 2):
                u, v = rng.randrange(n), rng.randrange(n)
                if u == v or (u, v) not in arcs:
                    continue
                arcs.remove((u, v))
                out_t, inn_t = build_adj(n, arcs)
                if not alpha_le(n, out_t, inn_t, 2):
                    arcs.add((u, v))
            w = [Fraction(rng.randint(0, 8)) for _ in range(n)]
            if sum(w) == 0:
                w[0] = Fraction(1)
        out, inn = build_adj(n, arcs)
        assert alpha_le(n, out, inn, 2)
        W = sum(w)

        # Find lex-max IS I* maximizing (w(N^+[I]), |N^+[I]|)
        ind_sets = [{i} for i in range(n)] + [
            {i, j} for i in range(n) for j in range(i + 1, n)
            if j not in out[i] and i not in out[j]
        ]
        Istar = max(ind_sets, key=lambda I: (sum(w[v] for v in reach1(out, I)), len(reach1(out, I))))
        assert sum(w[v] for v in reach1(out, Istar)) * 2 > W  # strict > W/2
        B = set(range(n)) - reach2(out, Istar)
        if B:
            nonqk_lex += 1
            # Thm 2.1(b): D[B] MUST be semicomplete (alpha = 1)!
            B_list = sorted(B)
            for i in range(len(B_list)):
                for j in range(i + 1, len(B_list)):
                    u, v = B_list[i], B_list[j]
                    assert v in out[u] or u in out[v], "B(I*) NOT semicomplete!"
            # Thm 2.1(c): every b in B has N^-(b) cap N^+[I*] = empty and A_0(b) != empty
            NpI = reach1(out, Istar)
            for b in B:
                assert not (inn[b] & NpI)
                assert len(NpI - out[b]) >= 1
        lex_checks += 1

        # Thm 2.2: Non-V_QK In-Domination Lemma
        qks = all_qks_alpha2(n, out, inn)
        V_qk = {v for q in qks for v in q}
        for v in range(n):
            if v not in V_qk:
                Bv = set(range(n)) - reach2(out, {v})
                assert Bv
                Bv_list = sorted(Bv)
                pos = {x: i for i, x in enumerate(Bv_list)}
                b_out = [{pos[y] for y in out[x] if y in pos} for x in Bv_list]
                for i, b in enumerate(Bv_list):
                    if is_qk(len(Bv_list), b_out, {i}):
                        assert v in out[b], "1-QK b of D[B({v})] did not point to v not in V_QK!"
                        non_vqk_checks += 1
    assert nonqk_lex >= 50, f"Expected >=50 non-QK lex-max I* cases, got {nonqk_lex}"
    print(f"  [PASS] New Thm 2.1 (Lex-Max Semicomplete-B(I*)): {lex_checks} checks ({nonqk_lex} non-QK I*, 0 non-SC B)")
    print(f"  [PASS] New Thm 2.2 (Non-V_QK In-Domination): {non_vqk_checks} exact checks")

    # 2.2 Exact Fraction witness W7_break_B2: breaks max(Phi_QK, B2-QK) >= W/2
    w7_b2_arcs = [(0,2),(1,0),(1,2),(2,3),(2,5),(3,0),(3,4),(4,0),(4,2),(5,0),(5,3),(5,4),(6,1)]
    w7_b2_w = [8, 11, 7, 5, 0, 2, 0]
    r_b2 = eval_alpha2_exact(7, w7_b2_arcs, w7_b2_w)
    assert max(r_b2["phi_qk"], r_b2["b2"]) == Fraction(31, 66) < Fraction(1, 2)
    assert r_b2["b12"] >= Fraction(1, 2)
    print(f"  [PASS] W7_break_B2: max(Phi_QK,B2)={max(r_b2['phi_qk'], r_b2['b2'])} < 1/2, B12={r_b2['b12']}, max_QK={r_b2['max_qk']}")

    # 2.3 Exact Fraction witness W7_break_BIstar: breaks max(Phi_QK, B(I*)) >= W/2 (strictly w > 0!)
    w7_bi_arcs = [(0,2),(1,3),(1,4),(2,1),(2,5),(3,0),(3,2),(4,2),(4,3),(5,0),(5,6),(6,0)]
    w7_bi_w = [11, 9, 8, 7, 2, 1, 1]
    r_bi = eval_alpha2_exact(7, w7_bi_arcs, w7_bi_w)
    assert max(r_bi["phi_qk"], r_bi["b_istar"]) == Fraction(37, 78) < Fraction(1, 2)
    assert r_bi["b12"] >= Fraction(1, 2)
    print(f"  [PASS] W7_break_BIstar (w>0): max(Phi_QK,B(I*))={max(r_bi['phi_qk'], r_bi['b_istar'])} < 1/2, B12={r_bi['b12']}, max_QK={r_bi['max_qk']}")

    # 2.4 Exact tight boundary W8_tight_PB: max(Phi_QK, B12) == 1/2 exactly (B12 = 0)
    w8_arcs = [(0,1),(0,5),(0,6),(1,3),(1,4),(1,7),(2,1),(2,3),(2,7),(3,0),(3,1),
               (4,1),(4,2),(4,3),(4,7),(5,0),(5,6),(6,3),(6,4),(6,7),(7,0),(7,1),(7,3),(7,6)]
    w8_w = [0, 0, 0, 0, 0, 0, 1, 1]
    r_w8 = eval_alpha2_exact(8, w8_arcs, w8_w)
    assert r_w8["phi_qk"] == Fraction(1, 2) and r_w8["b12"] == 0 and r_w8["max_qk"] == 1
    print(f"  [PASS] W8_tight_PB: exact Phi_QK={r_w8['phi_qk']}, B12={r_w8['b12']}, max_QK={r_w8['max_qk']}")


# ---------- Suite 3: Target 3 (Unconditional Strong P(D) Closure + Frontier) ----------

def run_suite_3():
    print("=== Suite 3: Target 3 — Unconditional Strong P(D) Closure & Frontier ===")
    rng = random.Random(303171)

    # 3.1 Verify bidirected odd cycles C_{2k+1}^{<->} (k=1..8) are 1-OKP and satisfy Strong P(D)
    for k in range(1, 9):
        m = 2 * k + 1
        arcs = [(i, (i + 1) % m) for i in range(m)] + [((i + 1) % m, i) for i in range(m)]
        out, inn = build_adj(m, arcs)
        Q1, Q2 = two_set_lemma_22a_plus(m, out, inn, range(m), [])
        assert not (Q1 & Q2) and is_qk(m, out, Q1) and is_qk(m, out, Q2)
        assert (reach1(out, Q1) | reach1(out, Q2)) == set(range(m))
        # Also check explicit formula Q1 = {0,2,...,2k-2}, Q2 = {1,3,...,2k-1}
        E1 = {2 * j for j in range(k)}
        E2 = {2 * j + 1 for j in range(k)}
        assert not (E1 & E2) and is_indep(out, E1) and is_indep(out, E2)
        assert reach1(out, E1) == set(range(m)) and reach1(out, E2) == set(range(m))
    print("  [PASS] Bidirected odd cycles C_{2k+1}^{<->} (k=1..8): 1-OKP & exact disjoint out-kernels")

    # 3.2 Exhaustive n=3, 4 source-free Delta^-(D) <= 2 via constructive 2-OKP + Lemma 2.2a+
    for n in (3, 4):
        cnt = 0
        # For each vertex, choose nonempty in-neighborhood of size 1 or 2
        in_choices = []
        for v in range(n):
            others = [u for u in range(n) if u != v]
            ch = [(u,) for u in others] + list(itertools.combinations(others, 2))
            in_choices.append(ch)
        for prod in itertools.product(*in_choices):
            arcs = [(u, v) for v in range(n) for u in prod[v]]
            out, inn = build_adj(n, arcs)
            A1, A2 = find_2okp_partition_delta2(n, out, inn)
            Q1, Q2 = two_set_lemma_22a_plus(n, out, inn, A1, A2)
            assert not (Q1 & Q2) and is_qk(n, out, Q1) and is_qk(n, out, Q2)
            assert (reach1(out, Q1) | reach1(out, Q2)) == set(range(n))
            cnt += 1
        print(f"  [PASS] Exhaustive n={n} source-free Delta^-<=2: {cnt}/{cnt} constructive Strong P(D)")

    # 3.3 Random + adversarial non-SC Delta^- <= 2 (incl. C_{2k+1}^{<->} source SCCs + sinks)
    din_cnt = 0
    for trial in range(150):
        if trial < 50:
            # Adversarial: C_{2k+1}^{<->} source SCC feeding into rest + sinks
            k = rng.randint(1, 3)
            m = 2 * k + 1
            r = rng.randint(2, 6)
            n = m + r
            arcs = [(i, (i + 1) % m) for i in range(m)] + [((i + 1) % m, i) for i in range(m)]
            for v in range(m, n):
                din = rng.randint(1, 2)
                parents = rng.sample([u for u in range(n) if u != v], din)
                for p in parents:
                    arcs.append((p, v))
        else:
            n = rng.randint(5, 13)
            arcs = []
            for v in range(n):
                din = rng.randint(1, 2)
                for p in rng.sample([u for u in range(n) if u != v], din):
                    arcs.append((p, v))
        out, inn = build_adj(n, arcs)
        assert is_source_free(n, inn) and max(len(inn[v]) for v in range(n)) <= 2
        A1, A2 = find_2okp_partition_delta2(n, out, inn)
        Q1, Q2 = two_set_lemma_22a_plus(n, out, inn, A1, A2)
        assert not (Q1 & Q2) and is_qk(n, out, Q1) and is_qk(n, out, Q2)
        assert (reach1(out, Q1) | reach1(out, Q2)) == set(range(n))
        # Exact Fraction StrongSim(D) check: 1/2 on Q1 + 1/2 on Q2
        for v in range(n):
            p_in = Fraction(int(v in Q1) + int(v in Q2), 2)
            p_cov = Fraction(int(v in reach1(out, Q1)) + int(v in reach1(out, Q2)), 2)
            assert p_in <= Fraction(1, 2) and p_cov >= Fraction(1, 2)
        din_cnt += 1
    print(f"  [PASS] Delta^-<=2 (incl. C_{{2k+1}}^{{<->}} source SCCs, sinks, digons): {din_cnt}/{din_cnt} constructive Strong P(D) & StrongSim")

    # 3.4 Random + adversarial non-SC Delta^+ <= 2 (incl. C_{2k+1}^{<->} sink SCCs + digons + sinks)
    dout_cnt = 0
    for trial in range(150):
        if trial < 50:
            # Adversarial: source-free prefix feeding into C_{2k+1}^{<->} sink SCC
            k = rng.randint(1, 3)
            m = 2 * k + 1
            r = rng.randint(3, 6)
            n = r + m
            arcs = [(i, (i + 1) % r) for i in range(r)]  # ensures prefix is source-free
            for i in range(r):
                if rng.random() < 0.7:
                    j = rng.choice([u for u in range(n) if u != i and (i, u) not in arcs])
                    arcs.append((i, j))
            for i in range(m):
                arcs.append((r + i, r + (i + 1) % m))
                arcs.append((r + (i + 1) % m, r + i))
        else:
            n = rng.randint(5, 13)
            arcs = [(i, (i + 1) % n) for i in range(n)]
            for i in range(n):
                if rng.random() < 0.7:
                    j = rng.choice([u for u in range(n) if u != i and (i, u) not in arcs])
                    arcs.append((i, j))
            # Optionally turn 1-2 vertices into sinks if source-free preserved
            for _ in range(2):
                z = rng.randrange(n)
                cand = [(u, v) for (u, v) in arcs if u != z]
                _, inn_c = build_adj(n, cand)
                if is_source_free(n, inn_c):
                    arcs = cand
        out, inn = build_adj(n, arcs)
        assert is_source_free(n, inn) and max(len(out[v]) for v in range(n)) <= 2
        A1, A2 = find_2okp_partition_delta2(n, out, inn)
        Q1, Q2 = two_set_lemma_22a_plus(n, out, inn, A1, A2)
        assert not (Q1 & Q2) and is_qk(n, out, Q1) and is_qk(n, out, Q2)
        assert (reach1(out, Q1) | reach1(out, Q2)) == set(range(n))
        dout_cnt += 1
    print(f"  [PASS] Delta^+<=2 (incl. C_{{2k+1}}^{{<->}} sink SCCs, sinks, digons): {dout_cnt}/{dout_cnt} constructive Strong P(D)")

    # 3.5 Frontier Refutations of Strong P(D) for Delta^+ <= 3, Delta^- <= 3, alpha <= 1, 2, 3
    # P_7 (Paley tournament, n=7, Delta^+=Delta^-=3, alpha=1)
    p7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    out_p7, inn_p7 = build_adj(7, p7_arcs)
    assert max(len(out_p7[v]) for v in range(7)) == 3
    assert max(len(inn_p7[v]) for v in range(7)) == 3
    assert alpha_le(7, out_p7, inn_p7, 1)
    p7_qks = [{i} for i in range(7) if is_qk(7, out_p7, {i})]
    assert len(p7_qks) == 7
    p7_disj = sum(1 for i in range(7) for j in range(i + 1, 7) if not (p7_qks[i] & p7_qks[j]))
    p7_sp = sum(1 for i in range(7) for j in range(i + 1, 7)
                if len(reach1(out_p7, p7_qks[i]) | reach1(out_p7, p7_qks[j])) == 7)
    assert p7_disj == 21 and p7_sp == 0
    print(f"  [PASS] Frontier Refutation P_7 (n=7, Delta^+=Delta^-=3, alpha=1): {p7_disj} disj pairs, {p7_sp} Strong P pairs")

    # W11_a3_noStrongP (n=11, alpha=3, source-free, 94 disjoint QK pairs, 0 Strong P pairs)
    w11_arcs = [
        (0,1),(0,2),(0,3),(0,6),(0,7),(1,0),(1,8),(1,9),(2,1),(2,5),(2,6),(2,7),(2,8),(2,10),
        (3,1),(3,2),(3,4),(3,7),(3,8),(3,9),(3,10),(4,0),(4,1),(4,2),(4,5),(4,8),
        (5,0),(5,3),(5,7),(5,8),(5,10),(6,1),(6,3),(6,4),(6,5),(6,9),
        (7,0),(7,4),(7,6),(7,9),(8,0),(8,1),(8,6),(9,7),(9,8),(10,0),(10,1),(10,4),(10,6)
    ]
    out11, inn11 = build_adj(11, w11_arcs)
    assert is_source_free(11, inn11) and alpha_le(11, out11, inn11, 3) and not alpha_le(11, out11, inn11, 2)
    # Enumerate ALL QKs of W11 (alpha=3 => at most 11+55+165 = 231 independent sets)
    qks11 = []
    for r in (1, 2, 3):
        for comb in itertools.combinations(range(11), r):
            S = set(comb)
            if is_qk(11, out11, S):
                qks11.append((S, reach1(out11, S)))
    disj11 = 0
    sp11 = 0
    for i in range(len(qks11)):
        for j in range(i + 1, len(qks11)):
            if not (qks11[i][0] & qks11[j][0]):
                disj11 += 1
                if len(qks11[i][1] | qks11[j][1]) == 11:
                    sp11 += 1
    assert disj11 == 94 and sp11 == 0
    print(f"  [PASS] Frontier Refutation W11_a3_noStrongP (n=11, alpha=3): {len(qks11)} QKs, {disj11} disj pairs, {sp11} Strong P pairs")


def main():
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 3 EXACT SUITES PASSED (0 failures).")


if __name__ == "__main__":
    main()
