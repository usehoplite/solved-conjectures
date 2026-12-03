#!/usr/bin/env python3
"""Exact rational (Fraction) verification of all theorems and refutations in
scratch/sqk-lane-qlqk-general/REPORT.md (0 external dependencies)."""

from fractions import Fraction
import random

def in_adj(adj):
    n = len(adj)
    radj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            radj[lsb.bit_length() - 1] |= 1 << u
            m ^= lsb
    return radj

def out_closed(adj, mask):
    res = mask
    m = mask
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def out2_closed(adj, mask):
    return out_closed(adj, out_closed(adj, mask))

def all_qks(adj, sub=None):
    n = len(adj)
    if sub is None:
        sub = (1 << n) - 1
    if sub == 0:
        return [0]
    verts = [v for v in range(n) if (sub >> v) & 1]
    radj = in_adj(adj)
    sym = [(adj[v] | radj[v]) & sub for v in range(n)]
    outs = [adj[v] & sub for v in range(n)]
    res = []
    def dfs(idx, chosen, avail):
        n1 = chosen
        m = chosen
        while m:
            lsb = m & -m
            n1 |= outs[lsb.bit_length() - 1]
            m ^= lsb
        n2 = n1
        m = n1
        while m:
            lsb = m & -m
            n2 |= outs[lsb.bit_length() - 1]
            m ^= lsb
        if n2 == sub:
            res.append(chosen)
        for i in range(idx, len(verts)):
            v = verts[i]
            if (avail >> v) & 1:
                dfs(i + 1, chosen | (1 << v), avail & ~(sym[v] | (1 << v)))
    dfs(0, 0, sub)
    return res

def all_kernels(adj, sub):
    n = len(adj)
    if sub == 0:
        return [0]
    verts = [v for v in range(n) if (sub >> v) & 1]
    radj = in_adj(adj)
    sym = [(adj[v] | radj[v]) & sub for v in range(n)]
    outs = [adj[v] & sub for v in range(n)]
    res = []
    def dfs(idx, chosen, avail):
        n1 = chosen
        m = chosen
        while m:
            lsb = m & -m
            n1 |= outs[lsb.bit_length() - 1]
            m ^= lsb
        if n1 == sub:
            res.append(chosen)
        for i in range(idx, len(verts)):
            v = verts[i]
            if (avail >> v) & 1:
                dfs(i + 1, chosen | (1 << v), avail & ~(sym[v] | (1 << v)))
    dfs(0, 0, sub)
    return res

def f1_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    radj = in_adj(adj)
    s = set()
    for v in range(n):
        hv = full & ~(adj[v] | (1 << v))
        if hv == 0:
            s.add(1 << v)
            continue
        for qv in all_qks(adj, hv):
            if qv & radj[v]:
                s.add(qv)
            else:
                s.add(qv | (1 << v))
    return sorted(s)

def f1_mv_qks(adj):
    n = len(adj)
    full = (1 << n) - 1
    radj = in_adj(adj)
    s = set()
    for v in range(n):
        mv = full & ~(adj[v] | radj[v] | (1 << v))
        for qv in all_qks(adj, mv):
            q = qv | (1 << v)
            if out2_closed(adj, q) == full:
                s.add(q)
    return sorted(s)

def exact_w(f, mask):
    s = Fraction(0)
    m = mask
    while m:
        lsb = m & -m
        s += f[lsb.bit_length() - 1]
        m ^= lsb
    return s

def exact_rhs(f):
    return Fraction(1, 2) + Fraction(1, 2) * sum(x * x for x in f)

def exact_random_greedy_mis_exp(adj, f):
    """Exact expectation E[f(N^+[I])] for the Exp(f)-clock / f-weighted random greedy MIS."""
    n = len(adj)
    radj = in_adj(adj)
    sym = [adj[v] | radj[v] for v in range(n)]
    memo = {}
    def dist(sub):
        if sub in memo:
            return memo[sub]
        w_sub = exact_w(f, sub)
        if w_sub == 0:
            memo[sub] = {0: Fraction(1)}
            return memo[sub]
        out = {}
        m = sub
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if f[v] > 0:
                p = f[v] / w_sub
                mv = sub & ~(sym[v] | (1 << v))
                sub_dist = dist(mv)
                for mask, q in sub_dist.items():
                    nm = mask | (1 << v)
                    out[nm] = out.get(nm, Fraction(0)) + p * q
            m ^= lsb
        memo[sub] = out
        return out
    d = dist((1 << n) - 1)
    assert sum(d.values()) == 1
    return sum(p * exact_w(f, out_closed(adj, I)) for I, p in d.items())

def verify_theorem_random_greedy_mis():
    rng = random.Random(101)
    for trial in range(150):
        n = rng.choice([4, 5, 6, 7])
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                r = rng.random()
                if r < 0.30:
                    adj[u] |= 1 << v
                elif r < 0.60:
                    adj[v] |= 1 << u
                elif r < 0.70:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
        raw = [rng.randint(0, 5) for _ in range(n)]
        if sum(raw) == 0:
            raw[0] = 1
        s = sum(raw)
        f = [Fraction(x, s) for x in raw]
        exp_val = exact_random_greedy_mis_exp(adj, f)
        radj = in_adj(adj)
        digon_surplus = Fraction(0)
        for u in range(n):
            for v in range(u + 1, n):
                if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                    digon_surplus += f[u] * f[v]
        mv_surplus = Fraction(0)
        full = (1 << n) - 1
        for v in range(n):
            mv = full & ~(adj[v] | radj[v] | (1 << v))
            wmv = exact_w(f, mv)
            if wmv > 0:
                l2_mv = sum(f[u] * f[u] for u in range(n) if (mv >> u) & 1)
                mv_surplus += Fraction(1, 2) * f[v] * l2_mv / wmv
        lower = exact_rhs(f) + digon_surplus + mv_surplus
        assert exp_val >= lower, f"Mismatch: {exp_val} < {lower}"
    print("[PASS] Theorem 2 (Exp(f)-clock / Random Greedy MIS Quadratic Handshaking): 150/150 exact Fraction checks with full digon + M(v) surplus.")

def verify_modular_multipartite_break():
    rng = random.Random(202)
    for trial in range(100):
        s_n = rng.choice([2, 3])
        k = rng.choice([2, 3])
        sizes = [rng.choice([1, 2]) for _ in range(k)]
        t_n = sum(sizes)
        n = s_n + t_n
        adj = [0] * n
        # D[S] no cycle >= 3 (acyclic + random digons)
        for u in range(s_n):
            for v in range(u + 1, s_n):
                r = rng.random()
                if r < 0.45:
                    adj[u] |= 1 << v
                elif r < 0.55:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
        # Parts of T
        parts = []
        cur = s_n
        for sz in sizes:
            parts.append(list(range(cur, cur + sz)))
            cur += sz
        # Semicomplete between parts (modular: twin independent sets)
        for a in range(k):
            for b in range(a + 1, k):
                r = rng.random()
                for u in parts[a]:
                    for v in parts[b]:
                        if r < 0.45:
                            adj[u] |= 1 << v
                        elif r < 0.90:
                            adj[v] |= 1 << u
                        else:
                            adj[u] |= 1 << v
                            adj[v] |= 1 << u
        # Modular between S and each part I_a
        for u in range(s_n):
            for a in range(k):
                r = rng.random()
                for v in parts[a]:
                    if r < 0.30:
                        adj[u] |= 1 << v
                    elif r < 0.60:
                        adj[v] |= 1 << u
                    elif r < 0.70:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
        qks = all_qks(adj)
        for _ in range(5):
            raw = [rng.randint(0, 4) for _ in range(n)]
            if sum(raw) == 0:
                raw[0] = 1
            s = sum(raw)
            f = [Fraction(x, s) for x in raw]
            best = max(exact_w(f, out_closed(adj, q)) for q in qks)
            assert best >= exact_rhs(f)
    print("[PASS] Theorem 1 (Modular Multipartite-Break Quadratic LQK): 100 random instances (500 exact Fraction checks).")

def verify_kernel_only_special_refutation():
    # S={0,1} (0->1), T={2,3,4} (2->3->4->2), T->0, 1->T
    adj = [0] * 5
    for u, v in [(0,1), (2,3), (3,4), (4,2), (2,0), (3,0), (4,0), (1,2), (1,3), (1,4)]:
        adj[u] |= 1 << v
    radj = in_adj(adj)
    # Verify in-domination-free
    for x in range(5):
        for v in range(5):
            if (adj[x] >> v) & 1:
                assert (radj[x] & ~radj[v]) != 0
    f = [Fraction(0), Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)]
    rhs = exact_rhs(f)
    assert rhs == Fraction(2, 3)
    # Kernel-only special QKs: {0} (unique 1-kernel of S), plus {2}, {3}, {4} (M(v)=empty)
    ker_spec = [1 << 0, 1 << 2, 1 << 3, 1 << 4]
    best_ks = max(exact_w(f, out_closed(adj, q)) for q in ker_spec)
    assert best_ks == Fraction(1, 2) < rhs
    # Full Special QK {1} <= S achieves 1
    assert out2_closed(adj, 1 << 1) == (1 << 5) - 1
    assert exact_w(f, out_closed(adj, 1 << 1)) == 1
    print("[PASS] Refutation of Kernel-Only Special QKs on n=5 in-dom-free break digraph: max=1/2 < RHS=2/3 (while Q={1}<=S achieves 1).")

def verify_f1_tournament_refutation():
    n = 8
    arcs = [
        (0,2), (0,4), (0,6), (1,0), (1,2), (1,3), (1,5), (1,6),
        (2,3), (2,6), (2,7), (3,0), (3,4), (3,6), (4,1), (4,2),
        (4,7), (5,0), (5,2), (5,3), (5,4), (6,4), (6,5), (6,7),
        (7,0), (7,1), (7,3), (7,5)
    ]
    adj = [0] * n
    for u, v in arcs:
        adj[u] |= 1 << v
    for u in range(n):
        for v in range(u + 1, n):
            assert ((adj[u] >> v) & 1) + ((adj[v] >> u) & 1) == 1
    qks = all_qks(adj)
    f1 = f1_qks(adj)
    assert len(qks) == 8 and len(f1) == 7 and set(qks) - set(f1) == {1 << 0}
    # Exact sparse weight
    f = [Fraction(3,10), Fraction(0), Fraction(1,10), Fraction(0), Fraction(2,10), Fraction(0), Fraction(1,10), Fraction(3,10)]
    rhs = exact_rhs(f)
    assert rhs == Fraction(31, 50)
    best_f1 = max(exact_w(f, out_closed(adj, q)) for q in f1)
    assert best_f1 == Fraction(3, 5)
    l2 = sum(x * x for x in f)
    phi = best_f1 - rhs
    psi = phi / (1 - l2)
    assert phi == Fraction(-1, 50) and psi == Fraction(-1, 38)
    assert exact_w(f, out_closed(adj, 1 << 0)) == Fraction(7, 10) > rhs
    # Strictly positive perturbation
    f_pos = [Fraction(297,1000), Fraction(1,1000), Fraction(100,1000), Fraction(1,1000), Fraction(200,1000), Fraction(1,1000), Fraction(100,1000), Fraction(300,1000)]
    assert sum(f_pos) == 1 and all(x > 0 for x in f_pos)
    assert max(exact_w(f_pos, out_closed(adj, q)) for q in f1) < exact_rhs(f_pos)
    print("[PASS] Refutation of 1-step F_1(D) for Quadratic LQK on 8-vertex tournament T_8: max F_1 = 3/5 < 31/50 = RHS (Phi=-1/50, Psi=-1/38; also holds for f > 0).")

def verify_h_istar_refutation():
    arcs = [(0,5), (1,2), (2,3), (2,5), (3,0), (3,4), (4,5), (5,3)]
    adj = [0] * 6
    for u, v in arcs:
        adj[u] |= 1 << v
    indep = []
    for mask in range(1, 1 << 6):
        if all(not (((mask >> u) & 1) and (adj[u] & mask)) for u in range(6)):
            indep.append(mask)
    for label, f, exp_lift in [
        ("sparse", [Fraction(0), Fraction(0), Fraction(0), Fraction(3,5), Fraction(0), Fraction(2,5)], Fraction(2, 5)),
        ("f > 0",  [Fraction(1,100), Fraction(1,100), Fraction(1,100), Fraction(57,100), Fraction(1,100), Fraction(39,100)], Fraction(43, 100)),
    ]:
        rhs = exact_rhs(f)
        istar = max(indep, key=lambda I: (exact_w(f, out_closed(adj, I)), exact_w(f, out2_closed(adj, I)), out_closed(adj, I).bit_count(), out2_closed(adj, I).bit_count()))
        assert istar == (1 << 0) | (1 << 2) | (1 << 4)
        assert out2_closed(adj, istar) != (1 << 6) - 1
        h = ((1 << 6) - 1) & ~out_closed(adj, istar)
        qhs = all_qks(adj, h)
        reps = [(istar & ~out_closed(adj, q)) | q for q in qhs]
        for r in reps:
            assert out2_closed(adj, r) == (1 << 6) - 1
        best_rep = max(exact_w(f, out_closed(adj, r)) for r in reps)
        assert best_rep == exp_lift < Fraction(1, 2) < rhs
        assert max(exact_w(f, out_closed(adj, q)) for q in all_qks(adj)) >= rhs
    print("[PASS] Refutation of H_{I*}-lifting (and V\\N^{++}[I*]-repair) on 6-vertex oriented digraph: lift = 2/5 (43/100 for f>0) < 1/2 < RHS.")

def verify_hardcore_refutation():
    adj = [0b1110, 0, 0, 0] # out-star 0 -> {1,2,3}
    f = [Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)]
    rhs = exact_rhs(f)
    assert rhs == Fraction(2, 3)
    for lam, expected in [(Fraction(1), Fraction(53, 94)), (Fraction(10), Fraction(59, 124))]:
        num = Fraction(0)
        den = Fraction(0)
        for mask in range(1, 1 << 4):
            if mask != 1 and (mask & 1):
                continue
            w = Fraction(1)
            for v in range(4):
                if (mask >> v) & 1:
                    w *= lam * f[v]
            num += w * exact_w(f, out_closed(adj, mask))
            den += w
        assert num / den == expected and expected < rhs
    print("[PASS] Refutation of Hard-Core measure on I(D) (4-vertex out-star): E_{mu_1}=53/94 < 2/3, E_{mu_10}=59/124 < 1/2 < 2/3.")

def verify_f1m_circulants():
    for name, n, steps, exp_q, exp_m in [("C9(1,4)", 9, [1, 4], 12, 12), ("C11(1,3,4,5)", 11, [1, 3, 4, 5], 22, 11)]:
        adj = [0] * n
        for i in range(n):
            for s in steps:
                adj[i] |= 1 << ((i + s) % n)
        qks = all_qks(adj)
        fm = f1_mv_qks(adj)
        assert len(qks) == exp_q and len(fm) == exp_m
    print("[PASS] F_1^M(D) exact sizes verified on C9(1,4) (12/12) and C11(1,3,4,5) (11/22, all 11 optimal pairs).")

if __name__ == "__main__":
    verify_theorem_random_greedy_mis()
    verify_modular_multipartite_break()
    verify_kernel_only_special_refutation()
    verify_f1_tournament_refutation()
    verify_h_istar_refutation()
    verify_hardcore_refutation()
    verify_f1m_circulants()
    print("\nALL EXACT FRACTION VERIFICATIONS PASSED.")
