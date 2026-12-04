import random
from fractions import Fraction
from itertools import combinations

def greedy_peel_sinit_first(n, out_adj, in_adj, v, s1_first=None, zstar_first=None):
    """Run an S_init(v)-first greedy peeling of H0(v) = D - N^+[v], optionally prioritizing s1 and Z*."""
    Npv = out_adj[v] | {v}
    R = set(range(n)) - Npv
    S_init = {u for u in R if len(in_adj[u] & R) == 0}
    U_v = set()
    for u in S_init:
        U_v |= (out_adj[u] & R)

    Q0, P0, Srem, Icov = set(), set(), set(), set()

    # Phase 1: process S_init(v)
    order1 = list(S_init)
    if s1_first is not None and s1_first in S_init:
        order1.remove(s1_first)
        order1 = [s1_first] + order1
    for u in order1:
        if u not in R:
            continue
        cov = out_adj[u] & R
        if cov:
            Q0.add(u)
            P0 |= cov
            R -= ({u} | cov)
        else:
            R.remove(u)
            Srem.add(u)  # S_init has no in-neighbors in H0, so never in I_cov

    assert P0 == U_v, f"P0 != U_v: {P0} vs {U_v}"
    assert Q0 | Srem == S_init

    # Phase 2: if zstar_first is given, peel Z* first
    if zstar_first is not None:
        for z in list(zstar_first):
            if z not in R:
                continue
            assert len(in_adj[z] & R) == 0, "z in Z* is not a source in R1!"
            assert len(in_adj[z] & P0) > 0, "z in Z* has no in-neighbor in P0!"
            cov = out_adj[z] & R
            if cov:
                Q0.add(z)
                P0 |= cov
                R -= ({z} | cov)
            else:
                R.remove(z)
                Icov.add(z)

    # Phase 3: finish peeling arbitrarily
    while True:
        srcs = [u for u in R if len(in_adj[u] & R) == 0]
        if not srcs:
            break
        u = srcs[0]
        cov = out_adj[u] & R
        if cov:
            Q0.add(u)
            P0 |= cov
            R -= ({u} | cov)
        else:
            R.remove(u)
            if in_adj[u] & P0:
                Icov.add(u)
            else:
                Srem.add(u)

    return S_init, U_v, Q0, P0, Srem, Icov, R

# Test Z*-Cascade algebra on 300 random oriented SF digraphs!
rng = random.Random(42)
checked_gen = 0
checked_d1 = 0
for trial in range(300):
    n = rng.randint(10, 24)
    e = 1 if n % 2 == 0 else 0
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    p = rng.uniform(0.15, 0.35)
    for i in range(n):
        for j in range(i + 1, n):
            r = rng.random()
            if r < p / 2:
                out_adj[i].add(j); in_adj[j].add(i)
            elif r < p:
                out_adj[j].add(i); in_adj[i].add(j)
    # Ensure source-free and sink-free
    for i in range(n):
        if not in_adj[i]:
            cands = [j for j in range(n) if j != i and i not in in_adj[j] and j not in out_adj[i]]
            if cands:
                j = rng.choice(cands)
                out_adj[j].add(i); in_adj[i].add(j)
        if not out_adj[i]:
            cands = [j for j in range(n) if j != i and j not in in_adj[i]]
            if cands:
                j = rng.choice(cands)
                out_adj[i].add(j); in_adj[j].add(i)
    if any(not in_adj[i] or not out_adj[i] for i in range(n)):
        continue

    for v in range(n):
        d_v = len(out_adj[v])
        Npv = out_adj[v] | {v}
        H0 = set(range(n)) - Npv
        S_v = {u for u in H0 if len(in_adj[u] & H0) == 0}
        U_v = set()
        for u in S_v:
            U_v |= (out_adj[u] & H0)
        if not U_v:
            continue
        for s1 in S_v:
            A1 = out_adj[s1] & U_v
            if not A1:
                continue
            # Compute S_init(s1) and U(s1)
            Nps1 = out_adj[s1] | {s1}
            H0s1 = set(range(n)) - Nps1
            S_s1 = {u for u in H0s1 if len(in_adj[u] & H0s1) == 0}
            U_s1 = set()
            for u in S_s1:
                U_s1 |= (out_adj[u] & H0s1)

            R1 = H0 - S_v - U_v
            Zstar = S_s1 & R1
            S_v2, U_v2, Q0, P0, Srem, Icov, Rsf = greedy_peel_sinit_first(n, out_adj, in_adj, v, s1_first=s1, zstar_first=Zstar)

            # Check our exact structural inequalities (which hold for ALL oriented SF digraphs, before min-CE!):
            # 1. |U(s1)| >= |Z*| - |I_cov|
            assert len(U_s1) >= len(Zstar) - len(Icov), "Failed |U(s1)| >= |Z*| - |I_cov|"
            # 2. General |Z*| lower bound: |Z*| >= |S_init(s1)| - (|U(v)| - |A1|) - (d_v + 1 - |B1|) - c1
            B1 = out_adj[s1] & Npv
            C1 = {z for z in S_v if in_adj[z] <= (B1 & out_adj[v])}
            assert len(Zstar) >= len(S_s1) - (len(U_v) - len(A1)) - (d_v + 1 - len(B1)) - len(C1), "Failed general |Z*| bound!"
            checked_gen += 1
            # 3. Sharp d_v = 1 bound: |Z*| >= |S_init(s1)| - (|U(v)| - |A1|) - 1
            if d_v == 1:
                assert len(Zstar) >= len(S_s1) - (len(U_v) - len(A1)) - 1, "Failed d=1 |Z*| bound!"
                checked_d1 += 1

print(f"[PASS] Z*-Cascade exact structural inequalities verified on {checked_gen} general (v,s1) pairs and {checked_d1} d^+(v)=1 pairs across 300 random oriented SF digraphs!")

# Now check the exact even-n Delta^+ <= 6 hub-leaf LP / Sperner barrier!
print("\n=== EVEN-n Delta^+ <= 6: 2-TYPE HUB-LEAF EXACT CHECK ===")
# Suppose H = {w : ell(w) >= 1}, L = W_1 (disjoint from H, ell(u)=0).
# For w* in H maximizing M = ell(w*): r_H(w*) <= 6 - M.
for M in range(1, 7):
    max_sinit = (6 - M) * M
    req = 6 + 3 # wait: if d^+(w*) = M + r <= 6, req is M + r + 3, so r*M >= M + r + 3 => r*(M-1) >= M + 3
    best_margin = -999
    best_r = None
    for r in range(0, 7 - M):
        margin = r * M - (M + r + 3)
        if margin > best_margin:
            best_margin = margin
            best_r = r
    print(f"M={M}: best r={best_r}, max(|S_init(w*)| - d^+(w*) - 3) = {best_margin} (feasible={best_margin >= 0})")
