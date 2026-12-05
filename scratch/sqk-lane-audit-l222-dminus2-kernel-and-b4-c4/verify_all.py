#!/usr/bin/env python3
"""
SQK Lane 225 — Exact Integer & Fraction Verification Suite
Targets:
  1. Independent Audit of Lane 222 (Thms 2.1, 2.2, 2.3; Lemmas 3.1, 3.2; Thm 3.1).
  2. Delta^- <= 2 Residual-Complement Kernel & Strong-P Breakthroughs
     (T5 refutation of Q2A, n=6 SC refutation of Q2B, Thms 2.A, 2.C, 2.D + sharp witnesses).
  3. Upgrade of Thm 3.1 to Non-Semicomplete K (Lemma A, Thm 3.1+, 160+ adversarial Fraction lifts).
"""

import random
from fractions import Fraction
from itertools import product


# ============================================================================
# Core Exact Digraph Utilities
# ============================================================================

def build_in(n, out):
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            assert u != v, "Loopless required"
            inn[v].add(u)
    return inn

def is_source_free(n, out):
    inn = build_in(n, out)
    return all(len(inn[v]) >= 1 for v in range(n))

def max_in_deg(n, out):
    inn = build_in(n, out)
    return max((len(inn[v]) for v in range(n)), default=0)

def n1_closed(out, S):
    res = set(S)
    for u in S:
        res |= out[u]
    return res

def n2_closed(out, S):
    r1 = n1_closed(out, S)
    res = set(r1)
    for u in r1:
        res |= out[u]
    return res

def is_indep(out, S):
    for u in S:
        if out[u] & S:
            return False
    return True

def is_qk(n, out, Q):
    return is_indep(out, Q) and len(n2_closed(out, Q)) == n

def is_out_kernel(V_sub, out, K):
    K = set(K)
    V_sub = set(V_sub)
    if not K.issubset(V_sub):
        return False
    if not is_indep(out, K):
        return False
    cov = set(K)
    for u in K:
        cov |= (out[u] & V_sub)
    return cov == V_sub

def is_strong_p(n, out, Q0, Q1):
    Q0, Q1 = set(Q0), set(Q1)
    if Q0 & Q1:
        return False
    if not (is_qk(n, out, Q0) and is_qk(n, out, Q1)):
        return False
    return len(n1_closed(out, Q0) | n1_closed(out, Q1)) == n

def find_kernel_exact(V_sub, out):
    """Exact backtracking solver for an outward kernel of D[V_sub]."""
    V_sub = set(V_sub)
    inn = {v: set() for v in V_sub}
    out_sub = {u: (out[u] & V_sub) for u in V_sub}
    for u in V_sub:
        for v in out_sub[u]:
            inn[v].add(u)

    def rec(uncov, avail, chosen):
        uncov = set(uncov)
        avail = set(avail)
        chosen = set(chosen)
        while True:
            changed = False
            for v in list(uncov):
                if not (inn[v] & avail):
                    if v not in avail:
                        return None
                    chosen.add(v)
                    uncov -= ({v} | out_sub[v])
                    avail -= ({v} | out_sub[v] | inn[v])
                    changed = True
                    break
            if not changed:
                break
        if not uncov:
            return chosen
        best_v = min(uncov, key=lambda v: len(inn[v] & avail) + (1 if v in avail else 0))
        cands = list(inn[best_v] & avail) + ([best_v] if best_v in avail else [])
        for u in cands:
            res = rec(uncov - ({u} | out_sub[u]), avail - ({u} | out_sub[u] | inn[u]), chosen | {u})
            if res is not None:
                return res
        return None

    return rec(V_sub, V_sub, set())

def all_qks(n, out):
    res = []
    adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
    def bt(i, cur, forb):
        if i == n:
            if cur and len(n2_closed(out, cur)) == n:
                res.append(frozenset(cur))
            return
        bt(i + 1, cur, forb)
        if i not in forb:
            bt(i + 1, cur | {i}, forb | {i} | adj[i])
    bt(0, set(), set())
    return res

def tarjan_sccs(V_sub, out):
    V_sub = set(V_sub)
    index = {}
    low = {}
    stack = []
    onstack = set()
    sccs = []
    idx = [0]
    def dfs(u):
        index[u] = low[u] = idx[0]
        idx[0] += 1
        stack.append(u)
        onstack.add(u)
        for v in out[u]:
            if v not in V_sub:
                continue
            if v not in index:
                dfs(v)
                low[u] = min(low[u], low[v])
            elif v in onstack:
                low[u] = min(low[u], index[v])
        if low[u] == index[u]:
            comp = set()
            while True:
                w = stack.pop()
                onstack.remove(w)
                comp.add(w)
                if w == u:
                    break
            sccs.append(comp)
    for u in V_sub:
        if u not in index:
            dfs(u)
    return sccs

def is_odd_cycle_free(V_sub, out):
    V_sub = set(V_sub)
    for comp in tarjan_sccs(V_sub, out):
        if len(comp) <= 1:
            continue
        # Strongly connected digraph has no odd directed cycle iff underlying graph is bipartite
        col = {}
        s = next(iter(comp))
        col[s] = 0
        q = [s]
        while q:
            u = q.pop()
            adj_u = (out[u] & comp) | {v for v in comp if u in out[v]}
            for v in adj_u:
                if v not in col:
                    col[v] = col[u] ^ 1
                    q.append(v)
                elif col[v] == col[u]:
                    return False
    return True

def richardson_kernel(V_sub, out):
    """Constructive Richardson outward kernel for any odd-cycle-free digraph D[V_sub]."""
    rem = set(V_sub)
    K = set()
    while rem:
        sccs = tarjan_sccs(rem, out)
        # Find a source SCC (no incoming arc from rem \ comp)
        src = None
        for comp in sccs:
            has_in = False
            for u in rem - comp:
                if out[u] & comp:
                    has_in = True
                    break
            if not has_in:
                src = comp
                break
        assert src is not None
        if len(src) == 1:
            A = set(src)
        else:
            # 2-color src; both color classes are outward kernels of src
            col = {}
            s = next(iter(src))
            col[s] = 0
            q = [s]
            while q:
                u = q.pop()
                adj_u = (out[u] & src) | {v for v in src if u in out[v]}
                for v in adj_u:
                    if v not in col:
                        col[v] = col[u] ^ 1
                        q.append(v)
                    else:
                        assert col[v] != col[u], "Odd cycle found!"
            A = {u for u, c in col.items() if c == 0}
        K |= A
        cov = set(A)
        for u in A:
            cov |= (out[u] & rem)
        rem -= cov
    assert is_out_kernel(V_sub, out, K)
    return K

def gen_random_dminus_sf(rng, n, max_in=2, allow_digons=True, allow_sinks=True):
    for _ in range(200):
        out = [set() for _ in range(n)]
        for v in range(n):
            deg = rng.randint(1, min(max_in, n - 1))
            cands = [u for u in range(n) if u != v and (allow_digons or u not in out[v])]
            if len(cands) < deg:
                cands = [u for u in range(n) if u != v]
            for u in rng.sample(cands, deg):
                out[u].add(v)
        if not allow_sinks and any(len(out[u]) == 0 for u in range(n)):
            continue
        if is_source_free(n, out) and max_in_deg(n, out) <= max_in:
            return out
    raise RuntimeError("Failed to generate random digraph")


# ============================================================================
# TARGET 1: Independent Audit of Lane 222
# ============================================================================

def audit_target1():
    print("=== TARGET 1: Independent Audit of Lane 222 (sc_8017f4525909bce5289c2c42acc56f06d6a2b63fb17daf2197581b6a1d287937) ===")
    rng = random.Random(22501)

    # [1.1] Theorem 2.1: Residual-Complement Kernel => Strong-P (80 instances incl. digons, sinks, non-SC, arb degree)
    cnt_21 = 0
    for trial in range(200):
        n = rng.randint(4, 10)
        max_in = 2 if trial < 120 else rng.randint(2, 4)
        out = gen_random_dminus_sf(rng, n, max_in=max_in, allow_digons=(trial % 2 == 0), allow_sinks=(trial % 3 == 0))
        qks = all_qks(n, out)
        for Q0 in qks:
            Q1 = find_kernel_exact(set(range(n)) - set(Q0), out)
            if Q1 is not None:
                assert is_out_kernel(set(range(n)) - set(Q0), out, Q1)
                assert is_strong_p(n, out, Q0, Q1), "Theorem 2.1 failed!"
                cnt_21 += 1
                break
        if cnt_21 >= 80:
            break
    assert cnt_21 >= 80
    print(f"  [1.1] Theorem 2.1 (Residual-Complement Kernel => Strong-P): {cnt_21}/80 exact instances — PASS")

    # [1.2] Theorem 2.2: Exact Two-Set Obstruction Q0 U B0 & 1-Cover Corollary + Sharp Catch W6_NK1_Only
    # Explicit 6-vertex sharp catch W6_NK1_Only:
    # Q0 = {0}, N+(0) = {1, 2}, R0 = {3, 4, 5}:
    #   0 -> 1, 2; 1 -> 3 (so 1 in B0 = (N+(Q0) cap N-(K1)) \ N+(K1));
    #   K1 = {3, 5} (kernel of R0: 3 -> 4, 5 -> 4);
    #   U0 = N+(Q0) \ (N+(K1) U N-(K1)) = {2}, so W0 = {2}, Q1 = K1 U W0 = {2, 3, 5};
    #   2 -> 4 -> 0 (so Q0 = {0} IS 2-reached by Q1 via 2->4->0, NOT 1-covered!);
    #   1 has ONLY in-neighbor 0 (d^-(1)=1), so dist(Q1, 1) = 3 > 2 => Q1 is NOT a QK of D!
    # Check d^- <= 2 and source-free:
    #   0 <- 4 (1); 1 <- 0 (1); 2 <- 0 (1); 3 <- 1, 5? Wait: 3, 5 indep so 3 <- 1 (1); 4 <- 2, 3 (2); 5 <- 2 (1) -> wait 2 in U0, 2->5 would put 2 in N-(K1)!
    #   Fix: make R0 = {3, 4, 5} with 3 -> 4, 4 -> 5? No, if 3->4->5, K1={3,5} is indep and covers R0; 5 <- 4 (1), 3 <- 1 (1), 4 <- 3, 2 (2), 0 <- 4 (1), 1 <- 0 (1), 2 <- 0 (1)!
    #   Check Q0={0} is QK: N+[0]={0,1,2}, N2[0]={0,1,2,3,4}, misses 5! So make 5 <- 4, 2? No, 2->5 puts 2 in N-(K1).
    #   Just use 5 vertices + sink 5 from 3! 3 -> 5 (so 3 covers 4, 5; K1={3} covers R0={3,4,5}, and N2[0] = {0,1,2,3,4,5} if 1->3, 2->4, 1->5)!
    #   Check: Q0={0}, N+(0)={1,2}, R0={3,4,5}; arcs: 0->1, 0->2, 1->3, 1->5, 2->4, 3->4, 3->5, 4->0.
    #   d^-: 0<-4(1), 1<-0(1), 2<-0(1), 3<-1(1), 4<-2,3(2), 5<-1,3(2). All in {1,2}!
    #   Q0={0}: N+[0]={0,1,2}, N2[0]={0,1,2,3,4,5} => QK!
    #   R0={3,4,5}: 3->4, 3->5 => K1={3} is kernel of R0!
    #   N+(Q0)={1,2}: 1->3 so 1 in N-(K1) \ N+(K1) = B0; 2 non-adj to 3 so U0={2}, W0={2}!
    #   Q1 = K1 U W0 = {2, 3}: indep!
    #   N+[Q1] = {2, 3, 4, 5}; N2[Q1] = {0, 2, 3, 4, 5} (since 2->4->0 and 3->4->0)!
    #   So Q0 = {0} IS in N2[Q1], YET B0 = {1} is NOT in N2[Q1]!!
    w6_out = [{1, 2}, {3, 5}, {4}, {4, 5}, {0}, set()]
    assert is_source_free(6, w6_out) and max_in_deg(6, w6_out) == 2
    Q0_w = {0}
    assert is_qk(6, w6_out, Q0_w)
    R0_w = set(range(6)) - n1_closed(w6_out, Q0_w)
    assert R0_w == {3, 4, 5}
    K1_w = {3}
    assert is_out_kernel(R0_w, w6_out, K1_w)
    NpQ0_w = w6_out[0]
    NK1_in = {v for v in range(6) if w6_out[v] & K1_w}
    NK1_out = n1_closed(w6_out, K1_w) - K1_w
    B0_w = (NpQ0_w & NK1_in) - NK1_out
    U0_w = NpQ0_w - (NK1_in | NK1_out)
    assert B0_w == {1} and U0_w == {2}
    W0_w = {2}
    Q1_w = K1_w | W0_w
    assert Q0_w.issubset(n2_closed(w6_out, Q1_w)), "Q0 must be 2-reached in W6_NK1_Only"
    assert not B0_w.issubset(n2_closed(w6_out, Q1_w)), "B0 must fail 2-reach in W6_NK1_Only"
    assert not is_qk(6, w6_out, Q1_w), "Q1 must NOT be QK in W6_NK1_Only"

    # Verify exact iff condition Q0 U B0 <= N2[Q1] and 1-cover corollary on 80 Delta^-<=2 SF instances
    cnt_22 = 0
    cnt_22_1cov = 0
    for trial in range(300):
        n = rng.randint(5, 10)
        out = gen_random_dminus_sf(rng, n, max_in=2, allow_digons=(trial % 2 == 0), allow_sinks=(trial % 3 == 0))
        qks = all_qks(n, out)
        checked_this = False
        for Q0 in qks:
            NpQ0 = n1_closed(out, Q0) - set(Q0)
            R0 = set(range(n)) - n1_closed(out, Q0)
            K1 = find_kernel_exact(R0, out)
            if K1 is None:
                continue
            NK1_in = {v for v in range(n) if out[v] & K1}
            NK1_out = n1_closed(out, K1) - K1
            B0 = (NpQ0 & NK1_in) - NK1_out
            U0 = NpQ0 - (NK1_in | NK1_out)
            W0 = find_kernel_exact(U0, out)
            if W0 is None:
                continue
            Q1 = K1 | W0
            assert is_indep(out, Q1) and not (set(Q0) & Q1)
            # Exact iff check:
            lhs = is_qk(n, out, Q1)
            rhs = (set(Q0) | B0).issubset(n2_closed(out, Q1))
            assert lhs == rhs, "Theorem 2.2 iff failed!"
            # 1-cover corollary check:
            if set(Q0).issubset(n1_closed(out, Q1)):
                assert lhs and is_strong_p(n, out, Q0, Q1), "Theorem 2.2 1-cover corollary failed!"
                cnt_22_1cov += 1
            checked_this = True
            break
        if checked_this:
            cnt_22 += 1
        if cnt_22 >= 80:
            break
    assert cnt_22 >= 80
    print(f"  [1.2] Theorem 2.2 (Exact Q0 U B0 iff + 1-Cover Cor + W6_NK1_Only): {cnt_22}/80 ({cnt_22_1cov} 1-cov) — PASS")

    # [1.3] Theorem 2.3: Odd-Cycle-in-R0 Rigidity for inclusion-maximal Q0
    # Construct explicit odd-cycle-in-R0 instances (C3, C5, C7) AND sample random ones
    cnt_23_odd = 0
    cnt_23_sing = 0
    for L in (3, 5, 7):
        # Build Delta^-<=2 SF with odd cycle C_L in R0 for inc-max Q0 of size (L+1)//2
        # Q0 = {0 .. k-1}, N+(Q0) = {k .. k+L-1}, C_L = {k+L .. k+2L-1}
        k = (L + 1) // 2
        n = k + 2 * L
        out = [set() for _ in range(n)]
        Q0 = set(range(k))
        N1 = list(range(k, k + L))
        C = list(range(k + L, k + 2 * L))
        for i in range(L):
            out[i % k].add(N1[i])          # Q0 -> N1
            out[N1[i]].add(C[i])           # N1 -> C (so C in N2(Q0))
            out[C[i]].add(C[(i + 1) % L])  # odd cycle C_L
            out[C[i]].add(i // 2)          # C -> Q0 (each q in Q0 gets <= 2 arcs!)
        assert is_source_free(n, out) and max_in_deg(n, out) <= 2
        assert is_qk(n, out, Q0)
        # Check inclusion-maximality of Q0
        adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
        assert all(any(q in adj[v] for q in Q0) for v in range(n) if v not in Q0)
        R0 = set(range(n)) - n1_closed(out, Q0)
        assert R0 == set(C) and not is_odd_cycle_free(R0, out)
        inn = build_in(n, out)
        for u in C:
            assert len(inn[u]) == 2
            assert len(out[u] & Q0) >= 1
        hit_Q0 = set().union(*(out[u] & Q0 for u in C))
        assert len(hit_Q0) >= (L + 1) // 2 and len(hit_Q0) >= 2
        cnt_23_odd += 1

    # Also verify on random Delta^-<=2 SF graphs: every inc-max singleton Q0 has odd-cycle-free R0,
    # and every inc-max Q0 with odd cycle in R0 satisfies |Q0| >= 2 and d^-(u)=2 on odd SCCs
    for trial in range(150):
        n = rng.randint(5, 9)
        out = gen_random_dminus_sf(rng, n, max_in=2, allow_digons=(trial % 2 == 0))
        adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
        inn = build_in(n, out)
        for Q0 in all_qks(n, out):
            if not all(any(q in adj[v] for q in Q0) for v in range(n) if v not in Q0):
                continue  # not inclusion-maximal
            R0 = set(range(n)) - n1_closed(out, Q0)
            ocf = is_odd_cycle_free(R0, out)
            if len(Q0) == 1:
                assert ocf, "Singleton inc-max Q0 cannot have odd cycle in R0!"
                cnt_23_sing += 1
            elif not ocf:
                # Every vertex in a non-bipartite SCC of D[R0] lies on an odd cycle in R0
                for comp in tarjan_sccs(R0, out):
                    if len(comp) >= 3 and not is_odd_cycle_free(comp, out):
                        for u in comp:
                            assert len(inn[u]) == 2 and len(out[u] & set(Q0)) >= 1
                        hit = set().union(*(out[u] & set(Q0) for u in comp))
                        assert len(hit) >= 2
                        cnt_23_odd += 1
    print(f"  [1.3] Theorem 2.3 (Odd-Cycle-in-R0 Rigidity): {cnt_23_odd} odd-R0 + {cnt_23_sing} singleton inc-max QKs — PASS")

    # [1.4] Lemma 3.1: 50 king-to-C4 patterns in 14 rotation orbits + K^(0) deterministic B_P-cover upgrade
    valid_pats = []
    for pat in product(range(4), repeat=4):
        if (pat[0] == 0 and pat[2] == 0) or (pat[1] == 0 and pat[3] == 0):
            continue
        if all(not (pat[i] in (2, 3) and pat[(i - 1) % 4] in (1, 3)) for i in range(4)):
            valid_pats.append(pat)
    orbits = {min(pat[r:] + pat[:r] for r in range(4)) for pat in valid_pats}
    assert len(valid_pats) == 50 and len(orbits) == 14
    k0_pats = [p for p in valid_pats if all(x in (0, 1) for x in p)]
    assert len(k0_pats) == 9
    for pat in k0_pats:
        for mask in range(16):
            BP = {i for i in range(4) if (mask >> i) & 1}
            miss = [i for i in BP if pat[i] == 0]
            if not miss:
                add = set()
            elif len(miss) == 1:
                add = {miss[0]}
            else:
                assert len(miss) == 2
                a, b = miss
                add = {a} if (a + 1) % 4 == b else {b}
            assert add.issubset(BP)
            # Check coverage of BP
            cov = {i for i in range(4) if pat[i] == 1} | add | {(x + 1) % 4 for x in add}
            assert BP.issubset(cov)
    print(f"  [1.4] Lemma 3.1 (50 patterns / 14 orbits / K^(0) B_P-cover upgrade): 9*16=144 checks — PASS")

    # [1.5] Lemma 3.2: Universal alpha <= 2 Weighted 1-Cover Lemma (100 exact Fraction instances)
    cnt_32 = 0
    for trial in range(500):
        n = rng.randint(2, 10)
        out = [set() for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < 0.3:
                    pass
                elif r < 0.6:
                    out[i].add(j)
                elif r < 0.9:
                    out[j].add(i)
                else:
                    out[i].add(j); out[j].add(i)
        adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
        if any(j not in adj[i] and k not in adj[i] and k not in adj[j]
               for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)):
            continue
        w = [Fraction(rng.randint(0, 15)) for _ in range(n)]
        W = sum(w)
        if W == 0:
            w[0] = Fraction(1); W = Fraction(1)
        # Build Lemma 3.2 distribution
        exp_cov = Fraction(0)
        for x in range(n):
            if w[x] == 0:
                continue
            Sx = [y for y in range(n) if y != x and y not in adj[x] and w[y] > 0]
            if Sx:
                yb = max(Sx, key=lambda y: sum(w[z] for z in Sx if z == y or z in out[y]))
                Ix = {x, yb}
            else:
                Ix = {x}
            assert is_indep(out, Ix) and len(Ix) <= 2
            exp_cov += (w[x] / W) * sum(w[v] for v in n1_closed(out, Ix))
        rhs = W / 2 + sum(x * x for x in w) / (2 * W)
        assert exp_cov >= rhs, f"Lemma 3.2 failed: {exp_cov} < {rhs}"
        cnt_32 += 1
        if cnt_32 >= 100:
            break
    assert cnt_32 >= 100
    print(f"  [1.5] Lemma 3.2 (Universal alpha<=2 Weighted 1-Cover): {cnt_32}/100 exact Fraction — PASS")

    # [1.6] Theorem 3.1: Unconditional |B|=4 C4-Proxy-Cycle JSS Closure for Semicomplete K (100 exact Fraction)
    cnt_31 = verify_b4_c4_suite(rng, semicomplete_only=True, target_count=100)
    print(f"  [1.6] Theorem 3.1 (|B|=4 C4-Proxy-Cycle, Semicomplete K): {cnt_31}/100 exact Fraction — PASS")


# ============================================================================
# Shared Exact Solver for |B| = 4 C4-Proxy-Cycle (Theorem 3.1 & Theorem 3.1+)
# ============================================================================

VALID_C4_PATS = [
    pat for pat in product(range(4), repeat=4)
    if not ((pat[0] == 0 and pat[2] == 0) or (pat[1] == 0 and pat[3] == 0))
    and all(not (pat[i] in (2, 3) and pat[(i - 1) % 4] in (1, 3)) for i in range(4))
]
K0_C4_PATS = [p for p in VALID_C4_PATS if all(x in (0, 1) for x in p)]

def upg_k0_exact(out, k, BP):
    miss = [b for b in BP if b not in out[k]]
    if not miss:
        return frozenset({k})
    if len(miss) == 1:
        return frozenset({k, miss[0]})
    b0, b1 = miss[0], miss[1]
    return frozenset({k, b0}) if b1 in out[b0] else frozenset({k, b1})

def phi_exact(n, out, p, m, dist):
    pP = sum(p)
    mM = sum(m)
    tot_w = sum(w for w, _ in dist)
    assert tot_w == Fraction(1), f"Distribution weights sum to {tot_w}"
    val = Fraction(0)
    for w, Q in dist:
        assert w >= 0
        assert is_qk(n, out, Q), f"Invalid QK: {Q}"
        cov_p = sum(p[v] for v in n1_closed(out, Q))
        sel_m = sum(m[v] for v in Q)
        val += w * (cov_p - sel_m)
    return val - pP / 2 + mM / 2

def construct_b4_c4_jss(n, out, p, m):
    """
    Deterministic closed-form JSS construction for |B|=4 C4-proxy-cycle (Theorem 3.1 & Theorem 3.1+).
    Returns (label, dist, phi_val) with phi_val >= 0 in exact Fraction arithmetic.
    """
    p = [Fraction(x) for x in p]
    m = [Fraction(x) for x in m]
    assert all(p[v] >= 0 and m[v] >= 0 and not (p[v] > 0 and m[v] > 0) for v in range(n))
    B = {0, 1, 2, 3}
    K = list(range(4, n))
    K_set = set(K)
    adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
    K0 = [k for k in K if not any(k in out[b] for b in B)]
    BP = [b for b in B if p[b] > 0]
    KP = [k for k in K if p[k] > 0]
    P = [v for v in range(n) if p[v] > 0]
    pP = sum(p)
    I0, I1 = frozenset({0, 2}), frozenset({1, 3})
    I0_ok = is_qk(n, out, I0)
    I1_ok = is_qk(n, out, I1)

    # Case 0: p(P) = 0
    if pP == 0:
        if len(K) <= 1:
            dist = [(Fraction(1, 2), I0), (Fraction(1, 2), I1)]
        else:
            dist = [(Fraction(1, 2), frozenset({K[0]})), (Fraction(1, 2), frozenset({K[1]}))]
        val = phi_exact(n, out, p, m, dist)
        assert val >= 0
        return "Case0_pP0", dist, val

    # Case 1: Both I0, I1 in QK(D) — Lemma A (100% unconditional, arbitrary K!)
    if I0_ok and I1_ok:
        if any(2 * p[b] >= pP for b in BP):
            dist = [(Fraction(1, 2), I0), (Fraction(1, 2), I1)]
            val = phi_exact(n, out, p, m, dist)
            assert val >= 0
            return "Case1_LemA_I0I1", dist, val
        dist = []
        for x in P:
            Sx = [y for y in P if y != x and y not in adj[x]]
            if Sx:
                yb = max(Sx, key=lambda y: sum(p[z] for z in Sx if z == y or z in out[y]))
                Q = frozenset({x, yb})
            else:
                Q = frozenset({x}) if x in K_set else (I0 if x in I0 else I1)
            dist.append((p[x] / pP, Q))
        val = phi_exact(n, out, p, m, dist)
        assert val >= 0
        return "Case1_LemA_DP", dist, val

    # At least one of I0, I1 is not a QK => Z0 or Z1 non-empty
    Z0 = [k for k in K0 if k not in n2_closed(out, I0)]
    Z1 = [k for k in K0 if k not in n2_closed(out, I1)]
    assert Z0 or Z1

    # Case 2: p(B_P) >= p(P)/2 (100% unconditional, arbitrary K!)
    pBP = sum(p[b] for b in BP)
    if 2 * pBP >= pP:
        z = Z0[0] if Z0 else Z1[0]
        Qz = upg_k0_exact(out, z, BP)
        if I1_ok and not I0_ok:
            dist = [(Fraction(1, 2), Qz), (Fraction(1, 2), I1)]
        elif I0_ok and not I1_ok:
            dist = [(Fraction(1, 2), Qz), (Fraction(1, 2), I0)]
        else:
            other = [k for k in Z1 if k != z]
            if other:
                z2 = other[0]
            else:
                # z in Z0 cap Z1 has in-neighbor in K0 \ {z} since D is source-free!
                inn_z = [k for k in K0 if k != z and z in out[k]]
                assert inn_z, "Source-free forces in-neighbor in K0 \\ {z}"
                z2 = inn_z[0]
            dist = [(Fraction(1, 2), Qz), (Fraction(1, 2), upg_k0_exact(out, z2, BP))]
        val = phi_exact(n, out, p, m, dist)
        assert val >= 0
        return "Case2_BHeavy", dist, val

    # Case 3a: Blocking-king adjacency (strictly generalizes semicomplete K!)
    K_even_P = [k for k in KP if k in out[0] or k in out[2]]
    K_odd_P = [k for k in KP if k in out[1] or k in out[3]]
    z0_adj = next((z for z in Z0 if all(w in adj[z] for w in K_even_P)), None) if not I0_ok else None
    z1_adj = next((z for z in Z1 if all(w in adj[z] for w in K_odd_P)), None) if not I1_ok else None
    if (I0_ok or z0_adj is not None) and (I1_ok or z1_adj is not None):
        dist = []
        for x in P:
            Sx = [y for y in P if y != x and y not in adj[x]]
            if Sx:
                yb = max(Sx, key=lambda y: sum(p[z] for z in Sx if z == y or z in out[y]))
                Q = frozenset({x, yb})
            else:
                Q = frozenset({x})
            if not (Q & K_set):
                if Q.issubset(I0):
                    Q = I0 if I0_ok else upg_k0_exact(out, z0_adj, BP)
                else:
                    Q = I1 if I1_ok else upg_k0_exact(out, z1_adj, BP)
            dist.append((p[x] / pP, Q))
        val = phi_exact(n, out, p, m, dist)
        assert val >= 0
        return "Case3a_BlockAdj", dist, val

    # Case 3b: Non-semicomplete K with blocking-king non-edges — try explicit deterministic candidates:
    cands = []
    # (i) Lem32 on KP using S_P(x) (zero m-cost!)
    wKP = sum(p[k] for k in KP)
    if wKP > 0:
        d_kp = []
        for k in KP:
            Sk = [y for y in P if y != k and y not in adj[k]]
            if Sk:
                yb = max(Sk, key=lambda y: sum(p[z] for z in Sk if z == y or z in out[y]))
                Q = frozenset({k, yb})
            elif k in K0:
                Q = upg_k0_exact(out, k, BP)
            else:
                Q = frozenset({k})
            d_kp.append((p[k] / wKP, Q))
        cands.append(("Case3b_Lem32_KP_to_P", d_kp))
    # (ii) nu_z* and 0.5*nu_z* + 0.5*nu_KP for z in Z0 U Z1
    for z in (Z0 + Z1):
        Sz = [y for y in P if y != z and y not in adj[z]]
        if Sz:
            wS = sum(p[y] for y in Sz)
            d_z = [(p[y] / wS, frozenset({z, y})) for y in Sz]
        else:
            d_z = [(Fraction(1), upg_k0_exact(out, z, BP))]
        cands.append(("Case3b_nu_z", d_z))
        if wKP > 0:
            d_mix = [(w / 2, Q) for w, Q in d_z] + [(w / 2, Q) for w, Q in d_kp]
            cands.append(("Case3b_mix_z_KP", d_mix))
    # (iii) nu_{R_z -> P} for z in Z0 U Z1
    for z in (Z0 + Z1):
        Rz = [r for r in KP if z in out[r] and r not in out[z]]
        wR = sum(p[r] for r in Rz)
        if wR > 0:
            d_r = []
            for r in Rz:
                Sr = [y for y in P if y != r and y not in adj[r]]
                if Sr:
                    yb = max(Sr, key=lambda y: sum(p[x] for x in Sr if x == y or x in out[y]))
                    Q = frozenset({r, yb})
                elif r in K0:
                    Q = upg_k0_exact(out, r, BP)
                else:
                    Q = frozenset({r})
                d_r.append((p[r] / wR, Q))
            cands.append(("Case3b_nu_Rz", d_r))

    for name, dist in cands:
        val = phi_exact(n, out, p, m, dist)
        if val >= 0:
            return name, dist, val
    raise AssertionError("No deterministic candidate achieved Phi >= 0!")

def gen_b4_c4_instance(rng, n_k, semicomplete_only=False, force_non_sc=False, block_i0=False):
    n = 4 + n_k
    for _ in range(800):
        out = [set() for _ in range(n)]
        for i in range(4):
            out[i].add((i + 1) % 4)
        for idx in range(n_k):
            k = 4 + idx
            pat = rng.choice(K0_C4_PATS) if (block_i0 and idx == 0) else rng.choice(VALID_C4_PATS)
            for i in range(4):
                if pat[i] in (1, 3):
                    out[k].add(i)
                if pat[i] in (2, 3):
                    out[i].add(k)
        k_even = {k for k in range(4, n) if k in out[0] or k in out[2]}
        ne = 0
        for i in range(4, n):
            for j in range(i + 1, n):
                r = rng.random()
                if semicomplete_only:
                    if r < 0.45:
                        out[i].add(j)
                    elif r < 0.90:
                        out[j].add(i)
                    else:
                        out[i].add(j); out[j].add(i)
                else:
                    if block_i0 and i == 4 and j in k_even:
                        if r < 0.55:
                            ne += 1
                        else:
                            out[4].add(j)
                    else:
                        if r < 0.40:
                            ne += 1
                        elif r < 0.70:
                            out[i].add(j)
                        elif r < 0.95:
                            out[j].add(i)
                        else:
                            out[i].add(j); out[j].add(i)
        if force_non_sc and ne == 0:
            continue
        adj = [out[u] | {v for v in range(n) if u in out[v]} for u in range(n)]
        if any(j not in adj[i] and k not in adj[i] and k not in adj[j]
               for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)):
            continue
        if not is_source_free(n, out):
            continue
        if not all(len(n2_closed(out, {k})) == n for k in range(4, n)):
            continue
        if not all(((i - 1) % 4) not in n2_closed(out, {i}) for i in range(4)):
            continue
        if block_i0 and is_qk(n, out, {0, 2}):
            continue
        return n, out
    return None

def verify_b4_c4_suite(rng, semicomplete_only, target_count):
    cnt = 0
    # Include |K| = 0, 1 explicitly for semicomplete_only
    if semicomplete_only:
        # |K| = 0: pure C4
        out0 = [{1}, {2}, {3}, {0}]
        for p, m in [([5, 3, 2, 1], [0, 0, 0, 0]), ([0, 0, 0, 0], [4, 7, 2, 9]), ([10, 0, 1, 0], [0, 20, 0, 30])]:
            construct_b4_c4_jss(4, out0, p, m)
            cnt += 1
    while cnt < target_count:
        n_k = rng.randint(1 if semicomplete_only else 2, 6)
        res = gen_b4_c4_instance(
            rng, n_k,
            semicomplete_only=semicomplete_only,
            force_non_sc=(not semicomplete_only),
            block_i0=(not semicomplete_only and cnt % 2 == 0),
        )
        if res is None:
            continue
        n, out = res
        for mode in ("zero_m", "heavy_M"):
            if cnt >= target_count:
                break
            p = [0] * n
            m = [0] * n
            if mode == "zero_m":
                for v in range(n):
                    p[v] = rng.randint(0, 20)
            else:
                for v in range(n):
                    if rng.random() < 0.5:
                        p[v] = rng.randint(0, 15)
                    else:
                        m[v] = rng.randint(5, 60)
            construct_b4_c4_jss(n, out, p, m)
            cnt += 1
    return cnt


# ============================================================================
# TARGET 2: Delta^- <= 2 Residual-Complement Kernel & Strong-P Theorems
# ============================================================================

def construct_dminus1_1cover_qk(V_sub, out, omitted_map):
    r"""
    For a digraph H = D[V_sub] with Delta^-(H) <= 1, construct an independent QK Q1 of H
    whose closed out-neighborhood in H is EXACTLY V_sub \ {omitted_map[Z] : Z odd cycle of H}.
    """
    V_sub = set(V_sub)
    inn = {v: set() for v in V_sub}
    out_sub = {u: (out[u] & V_sub) for u in V_sub}
    for u in V_sub:
        for v in out_sub[u]:
            inn[v].add(u)
    assert all(len(inn[v]) <= 1 for v in V_sub), "Delta^-(H) <= 1 required"

    # Find weakly connected components
    vis = set()
    Q1 = set()
    for start in V_sub:
        if start in vis:
            continue
        # BFS weak component
        comp = set()
        q = [start]
        vis.add(start)
        while q:
            u = q.pop()
            comp.add(u)
            for w in out_sub[u] | inn[u]:
                if w not in vis:
                    vis.add(w)
                    q.append(w)
        # Check if comp has a source (root of out-tree) or a unique cycle
        roots = [v for v in comp if len(inn[v]) == 0]
        if roots:
            r = roots[0]
            # Even depth from r
            dist = {r: 0}
            qq = [r]
            while qq:
                u = qq.pop(0)
                for w in out_sub[u]:
                    dist[w] = dist[u] + 1
                    qq.append(w)
            Q1 |= {u for u, d in dist.items() if d % 2 == 0}
        else:
            # Follow backward pointers to find unique directed cycle
            u = next(iter(comp))
            seen = {}
            step = 0
            while u not in seen:
                seen[u] = step
                step += 1
                u = next(iter(inn[u]))
            # Cycle vertices in forward order
            cyc = [u]
            cur = next(iter(out_sub[u] & comp))
            # Careful: u might have multiple out-neighbors; trace backward instead!
            cyc_rev = [u]
            cur = next(iter(inn[u]))
            while cur != u:
                cyc_rev.append(cur)
                cur = next(iter(inn[cur]))
            cyc = list(reversed(cyc_rev))
            cyc_set = set(cyc)
            L = len(cyc)
            if L % 2 == 0:
                # Pick even indices on cycle
                cyc_Q = {cyc[i] for i in range(0, L, 2)}
                omitted = None
            else:
                key = frozenset(cyc_set)
                c_omit = omitted_map[key]
                idx = cyc.index(c_omit)
                # Rotate so c_omit is at index 0; pick indices 1, 3, ..., L-2
                cyc_rot = cyc[idx:] + cyc[:idx]
                cyc_Q = {cyc_rot[i] for i in range(1, L - 1, 2)}
                omitted = c_omit
            Q1 |= cyc_Q
            # Propagate down hanging out-trees off cyc
            for v in cyc:
                # Distance 0 if v in cyc_Q; if v is covered by cyc_Q (v != omitted and v not in cyc_Q),
                # its tree children are uncovered (depth 1 -> put children in Q1 at depth 1? Wait:
                # if v is in cyc_Q, children are covered (not in Q1), grandchildren are in Q1;
                # if v is NOT in cyc_Q (either covered on cycle or omitted!), children are NOT covered by cyc_Q,
                # so children MUST be in Q1 (even distance from children)!
                for child in out_sub[v]:
                    if child in cyc_set:
                        continue
                    start_in = (v not in cyc_Q)
                    dist = {child: 0 if start_in else 1}
                    qq = [child]
                    while qq:
                        x = qq.pop(0)
                        for w in out_sub[x]:
                            dist[w] = dist[x] + 1
                            qq.append(w)
                    Q1 |= {x for x, d in dist.items() if d % 2 == 0}
    return Q1

def matching_indep_transversal(parts, edges):
    """
    4-line constructive Matching Independent Transversal Lemma:
    Given disjoint parts Z_1, ..., Z_r with |Z_i| >= 2 and a matching `edges` (max degree <= 1),
    returns an independent transversal {c_1, ..., c_r} with c_i in Z_i.
    """
    partner = {}
    for u, v in edges:
        assert u not in partner and v not in partner, "Must be a matching (Delta <= 1)"
        partner[u] = v
        partner[v] = u
    part_of = {}
    rem_parts = {}
    for idx, P in enumerate(parts):
        assert len(P) >= 2
        rem_parts[idx] = set(P)
        for u in P:
            part_of[u] = idx
    chosen = {}
    active = set(rem_parts.keys())
    priority = []  # parts that just lost a vertex
    while active:
        while priority and priority[-1] not in active:
            priority.pop()
        idx = priority.pop() if priority else next(iter(active))
        # Pick any remaining vertex in rem_parts[idx] (guaranteed non-empty!)
        assert len(rem_parts[idx]) >= 1
        u = next(iter(rem_parts[idx]))
        chosen[idx] = u
        active.remove(idx)
        if u in partner:
            v = partner[u]
            j = part_of[v]
            if j in active and v in rem_parts[j]:
                rem_parts[j].remove(v)
                priority.append(j)
    # Verify independent transversal
    res = set(chosen.values())
    for u, v in edges:
        assert not (u in res and v in res)
    return chosen

def verify_target2():
    print("=== TARGET 2: Delta^- <= 2 Residual-Complement Kernel & Strong-P Theorems ===")
    rng = random.Random(22502)

    # [2.1] Exact Refutations of Q2A (T5) and Q2B (n=6 2-in-reg SC)
    # T5 = C_5(1, 2): i -> i+1, i+2 (mod 5)
    t5_out = [{(i + 1) % 5, (i + 2) % 5} for i in range(5)]
    assert is_source_free(5, t5_out) and max_in_deg(5, t5_out) == 2
    t5_qks = all_qks(5, t5_out)
    assert len(t5_qks) == 5 and all(len(q) == 1 for q in t5_qks)
    assert all(find_kernel_exact(set(range(5)) - set(q), t5_out) is None for q in t5_qks)
    assert is_strong_p(5, t5_out, {0}, {2})

    # n=6 2-in-reg SC witness with NO odd-cycle-free D - Q0, yet HAVING a kernel in D - Q0
    # From our exhaustive C++17 screen:
    w6_ocf_arcs = [(0,1),(0,3),(0,4),(0,5),(1,0),(1,2),(2,0),(2,5),(3,1),(3,2),(4,3),(5,4)]
    w6_ocf_out = [set() for _ in range(6)]
    for u, v in w6_ocf_arcs:
        w6_ocf_out[u].add(v)
    assert is_source_free(6, w6_ocf_out) and max_in_deg(6, w6_ocf_out) == 2
    assert len(tarjan_sccs(set(range(6)), w6_ocf_out)) == 1  # SC
    w6_qks = all_qks(6, w6_ocf_out)
    assert all(not is_odd_cycle_free(set(range(6)) - set(q), w6_ocf_out) for q in w6_qks)
    assert any(find_kernel_exact(set(range(6)) - set(q), w6_ocf_out) is not None for q in w6_qks)
    print("  [2.1] Exact Refutations: Q2A (T5, n=5) & Q2B (n=6 2-in-reg SC) — PASS")

    # [2.2] Theorem 2.A: Unconditional Odd-Cycle-Free / Bipartite Strong-P (Arbitrary Degree, 60 instances)
    cnt_2a = 0
    for trial in range(60):
        n = rng.randint(4, 14)
        # Build bipartite (or odd-cycle-free with DAG between bipartite SCCs) SF digraph of arbitrary degree
        part = [i % 2 for i in range(n)]
        out = [set() for _ in range(n)]
        for v in range(n):
            opp = [u for u in range(n) if part[u] != part[v]]
            deg = rng.randint(1, min(len(opp), 4))
            for u in rng.sample(opp, deg):
                out[u].add(v)
        assert is_source_free(n, out) and is_odd_cycle_free(set(range(n)), out)
        Q0 = richardson_kernel(set(range(n)), out)
        Q1 = richardson_kernel(set(range(n)) - Q0, out)
        assert is_strong_p(n, out, Q0, Q1)
        cnt_2a += 1
    print(f"  [2.2] Theorem 2.A (Unconditional Odd-Cycle-Free Strong-P, arb degree): {cnt_2a}/60 — PASS")

    # [2.3] Theorem 2.C: Kernel-Admitting Delta^-<=2 Single-Odd-Cycle Strong-P (40 instances)
    cnt_2c = 0
    for trial in range(40):
        L = rng.choice([3, 5, 7])
        k_sz = rng.randint(2, 5)
        t_sz = rng.randint(0, 4)
        n = k_sz + L + t_sz
        out = [set() for _ in range(n)]
        K = list(range(k_sz))
        Z = list(range(k_sz, k_sz + L))
        T = list(range(k_sz + L, n))
        # Odd cycle Z
        for i in range(L):
            out[Z[i]].add(Z[(i + 1) % L])
            out[rng.choice(K)].add(Z[i])
        # Hanging out-tree vertices T
        for idx, t in enumerate(T):
            out[rng.choice(K)].add(t)
            if rng.random() < 0.7:
                out[rng.choice(Z + T[:idx])].add(t)
        # Give every q in K in-degree 2 from Z U T (so 2-in-regular on K!)
        H_verts = Z + T
        for q in K:
            for u in rng.sample(H_verts, 2):
                out[u].add(q)
        assert is_source_free(n, out) and max_in_deg(n, out) <= 2
        assert is_out_kernel(set(range(n)), out, K)
        # Theorem 2.C: pick ANY c in Z as omitted vertex; Q1 2-reaches all of K!
        Q1 = construct_dminus1_1cover_qk(H_verts, out, {frozenset(Z): Z[0]})
        assert is_strong_p(n, out, K, Q1)
        cnt_2c += 1
    print(f"  [2.3] Theorem 2.C (Kernel-Admitting Delta^-<=2 Single-Odd-Cycle Strong-P): {cnt_2c}/40 — PASS")

    # [2.4] Theorem 2.D: Kernel-Admitting 2-In-Regular Bounded-Cycle-Exit / 2-Regular Strong-P (60 instances)
    cnt_2d = 0
    for trial in range(60):
        r_cyc = rng.randint(2, 4)
        lens = [rng.choice([3, 5]) for _ in range(r_cyc)]
        Z_list = []
        cur = 0
        for L in lens:
            Z_list.append(list(range(cur, cur + L)))
            cur += L
        all_Z = [u for Z in Z_list for u in Z]
        # Randomly pair vertices of all_Z into a matching to form d^-=2 vertices of K (each u in Z has d^+_K(u) <= 1!)
        perm = list(all_Z)
        rng.shuffle(perm)
        K = []
        edges_conf = []
        k_in = []
        i = 0
        while i + 1 < len(perm):
            u, v = perm[i], perm[i + 1]
            k_in.append((u, v))
            # Conflict edge only if u and v are in DIFFERENT odd cycles
            if not any(u in Z and v in Z for Z in Z_list):
                edges_conf.append((u, v))
            i += 2
        # Also add a few extra K vertices with in-neighbors from non-cycle tree vertices if needed
        k_sz = max(len(k_in), 2)
        n = cur + k_sz
        out = [set() for _ in range(n)]
        K_verts = list(range(cur, n))
        for Z in Z_list:
            L = len(Z)
            for j in range(L):
                out[Z[j]].add(Z[(j + 1) % L])
                out[rng.choice(K_verts)].add(Z[j])
        for idx, (u, v) in enumerate(k_in):
            out[u].add(K_verts[idx])
            out[v].add(K_verts[idx])
        for idx in range(len(k_in), k_sz):
            # Give extra K vertex 2 in-neighbors from unused Z if any, else skip
            pass
        # Ensure every K vertex is source-free (all K_verts have len(k_in) == k_sz if len(all_Z) >= 4)
        if len(k_in) < k_sz:
            continue
        assert is_source_free(n, out) and max_in_deg(n, out) <= 2
        assert is_out_kernel(set(range(n)), out, K_verts)
        chosen = matching_indep_transversal(Z_list, edges_conf)
        omitted_map = {frozenset(Z_list[idx]): chosen[idx] for idx in range(r_cyc)}
        Q1 = construct_dminus1_1cover_qk(all_Z, out, omitted_map)
        assert is_strong_p(n, out, K_verts, Q1)
        cnt_2d += 1

    # Sharp Boundary Witness 1 for Thm 2.D: 6-vertex C3 + 3 digons (d^-(q) = 1 breaks fixed-K mate!)
    w_c3dig = [{1, 3}, {2, 4}, {0, 5}, {0}, {1}, {2}]
    K_w1 = {3, 4, 5}
    assert is_source_free(6, w_c3dig) and max_in_deg(6, w_c3dig) == 2 and is_out_kernel(set(range(6)), w_c3dig, K_w1)
    assert all(not (set(q).isdisjoint(K_w1)) for q in all_qks(6, w_c3dig))  # NO QK disjoint from K_w1!
    assert is_strong_p(6, w_c3dig, {0, 4, 5}, {1, 3})  # Yet Strong-P holds via modified Q0!

    # Sharp Boundary Witness 2 for Thm 2.D: 15-vertex 2-in-regular Z1 U Z2 + {q_{i,j}} (d^+_K(u) = 3 breaks fixed-K mate!)
    # Vertices: 0,1,2 (Z1), 3,4,5 (Z2), 6..14 (q_{i,j} for i in 0..2, j in 0..2)
    w15_out = [set() for _ in range(15)]
    for i in range(3):
        w15_out[i].add((i + 1) % 3)
        w15_out[3 + i].add(3 + (i + 1) % 3)
    for i in range(3):
        for j in range(3):
            q = 6 + 3 * i + j
            w15_out[i].add(q)
            w15_out[3 + j].add(q)
    for v in range(6):
        w15_out[6].add(v)  # q_{0,0} dominates Z1 U Z2!
    K_w2 = set(range(6, 15))
    assert is_source_free(15, w15_out) and max_in_deg(15, w15_out) == 2
    assert all(len(build_in(15, w15_out)[v]) == 2 for v in range(15))  # 2-in-regular!
    assert is_out_kernel(set(range(15)), w15_out, K_w2)
    # Verify NO independent subset of Z1 U Z2 is a QK of D:
    for a in (set(), {0}, {1}, {2}):
        for b in (set(), {3}, {4}, {5}):
            S = a | b
            assert not is_qk(15, w15_out, S)
    # Yet Strong-P holds via Q0' = {0, 3, 10, 11, 13, 14} (i.e. a0, b0, q_{1,1}, q_{1,2}, q_{2,1}, q_{2,2})!
    Q0_w2 = {0, 3, 10, 11, 13, 14}
    assert is_qk(15, w15_out, Q0_w2)
    Q1_w2 = find_kernel_exact(set(range(15)) - Q0_w2, w15_out)
    assert Q1_w2 is not None and is_strong_p(15, w15_out, Q0_w2, Q1_w2)
    print(f"  [2.4] Theorem 2.D (Kernel-Admitting 2-In-Reg Bounded-Exit Strong-P): {cnt_2d} instances + 2 sharp witnesses (6v, 15v) — PASS")


# ============================================================================
# TARGET 3: Theorem 3.1+ (Non-Semicomplete K, |B|=4 C4-Proxy-Cycle)
# ============================================================================

def verify_target3():
    print("=== TARGET 3: Theorem 3.1+ (Non-Semicomplete K, |B|=4 C4-Proxy-Cycle JSS Closure) ===")
    rng = random.Random(22503)

    # [3.1] Lemma A (Arbitrary non-semicomplete K with I0, I1 in QK(D)): 60 exact Fraction instances
    cnt_la = 0
    while cnt_la < 60:
        n_k = rng.randint(2, 6)
        res = gen_b4_c4_instance(rng, n_k, semicomplete_only=False, force_non_sc=True, block_i0=False)
        if res is None:
            continue
        n, out = res
        if not (is_qk(n, out, {0, 2}) and is_qk(n, out, {1, 3})):
            continue
        p = [rng.randint(0, 20) if rng.random() < 0.6 else 0 for _ in range(n)]
        m = [0 if p[v] > 0 else rng.randint(0, 50) for v in range(n)]
        if sum(p) == 0:
            p[0] = 5; m[0] = 0
        label, dist, val = construct_b4_c4_jss(n, out, p, m)
        assert label.startswith("Case1_LemA") and val >= 0
        cnt_la += 1
    print(f"  [3.1] Lemma A (Arbitrary Non-SC K, I0 & I1 QKs): {cnt_la}/60 exact Fraction — PASS")

    # [3.2] Full 160+ adversarial non-semicomplete-K instances (incl. block_i0=True, zero-m, heavy-M,
    #       plus handcrafted 12v and 15v worst-case non-SC-K graphs!)
    breakdown = {}
    cnt_3p = 0

    # Handcrafted 12v adversarial graph (I0 not QK, z=4 non-adj to S_z={8,9,10} in K(2), R_z={5,6,7} in K_odd\K_even)
    n12 = 12
    out12 = [set() for _ in range(n12)]
    for i in range(4): out12[i].add((i + 1) % 4)
    for b in range(4): out12[4].add(b); out12[11].add(b)
    out12[4].add(11); out12[11].add(4)
    for r in (5, 6, 7):
        out12[1].add(r); out12[r].update({2, 3, 4, 11, 8, 9, 10}); out12[11].add(r)
    out12[5].add(6); out12[6].add(7); out12[7].add(5)
    for w in (8, 9, 10):
        for b in range(4): out12[b].add(w)
        out12[w].add(11)
    out12[8].add(9); out12[9].add(10); out12[10].add(8)
    for p12, m12 in [
        ([100, 100, 0, 0, 0, 100, 100, 100, 50, 50, 50, 0], [0]*12),
        ([100, 100, 0, 0, 0, 100, 100, 100, 50, 50, 50, 0], [0,0,0,0,500,0,0,0,0,0,0,500]),
        ([25, 25, 25, 25, 0, 10, 10, 10, 40, 40, 40, 0], [0,0,0,0,1000,0,0,0,0,0,0,0]),
    ]:
        lbl, _, _ = construct_b4_c4_jss(n12, out12, p12, m12)
        breakdown[lbl] = breakdown.get(lbl, 0) + 1
        cnt_3p += 1

    # Handcrafted 15v 3-block cyclic worst-case graph (both I0, I1 not QKs, R_z non-adj to S_z!)
    n15 = 15
    out15 = [set() for _ in range(n15)]
    for i in range(4): out15[i].add((i + 1) % 4)
    for b in range(4): out15[4].add(b)
    for a in (5, 6, 7): out15[4].add(a)
    for a in (5, 6, 7):
        for b in range(4): out15[b].add(a)
        for r in (8, 9, 10): out15[a].add(r)
    out15[5].add(6); out15[6].add(7); out15[7].add(5)
    for r in (8, 9, 10):
        for b in range(4): out15[r].add(b)
        out15[r].add(4)
    out15[8].add(9); out15[9].add(10); out15[10].add(8)
    for s in (11, 12, 13):
        for b in range(4): out15[b].add(s)
        for a in (5, 6, 7): out15[s].add(a)
    out15[11].add(12); out15[12].add(13); out15[13].add(11)
    for v in range(14): out15[14].add(v)
    for v in range(4, 14): out15[v].add(14)
    for p15, m15 in [
        ([25,25,25,25, 0, 50,50,50, 50,50,50, 50,50,50, 0], [0]*15),
        ([25,25,25,25, 0, 50,50,50, 50,50,50, 50,50,50, 0], [0]*4+[1000]+[0]*9+[1000]),
        ([50,50,0,0, 0, 0,0,0, 40,40,40, 300,300,300, 0], [0]*15),
    ]:
        lbl, _, _ = construct_b4_c4_jss(n15, out15, p15, m15)
        breakdown[lbl] = breakdown.get(lbl, 0) + 1
        cnt_3p += 1

    while cnt_3p < 160:
        n_k = rng.randint(2, 6)
        res = gen_b4_c4_instance(rng, n_k, semicomplete_only=False, force_non_sc=True, block_i0=(cnt_3p % 3 != 0))
        if res is None:
            continue
        n, out = res
        for mode in ("zero_m", "heavy_M", "B_heavy"):
            if cnt_3p >= 160:
                break
            p = [0] * n
            m = [0] * n
            if mode == "zero_m":
                for v in range(n):
                    p[v] = rng.randint(0, 20)
            elif mode == "heavy_M":
                for v in range(n):
                    if rng.random() < 0.5:
                        p[v] = rng.randint(0, 15)
                    else:
                        m[v] = rng.randint(10, 80)
            else:
                for b in range(4):
                    p[b] = rng.randint(15, 40)
                for k in range(4, n):
                    if rng.random() < 0.5:
                        p[k] = rng.randint(0, 10)
                    else:
                        m[k] = rng.randint(10, 60)
            lbl, _, _ = construct_b4_c4_jss(n, out, p, m)
            breakdown[lbl] = breakdown.get(lbl, 0) + 1
            cnt_3p += 1
    print(f"  [3.2] Theorem 3.1+ Adversarial Non-SC-K Suite: {cnt_3p}/160 exact Fraction — PASS")
    print(f"        Breakdown: {breakdown}")


if __name__ == "__main__":
    audit_target1()
    verify_target2()
    verify_target3()
    print("\nALL SQK LANE 225 EXACT VERIFICATION SUITES PASSED!")
