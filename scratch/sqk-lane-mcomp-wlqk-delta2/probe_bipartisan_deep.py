#!/usr/bin/env python3
import random
from fractions import Fraction
from probe_bipartisan_and_delta2 import get_qks, get_mcomp, exact_wlqk_fraction

# 1. Check G9_FSQK_CE and G12_FSQK_34 M-Comp Plain WLQK
G9 = [320, 192, 384, 65, 130, 260, 32, 8, 16]
G12 = [2944, 1808, 3616, 3392, 1792, 3584, 3328, 2816, 1028, 2056, 257, 514]
for name, n, adj in [("G9_FSQK_CE", 9, G9), ("G12_FSQK_34", 12, G12)]:
    mc = get_mcomp(n, adj)
    val = exact_wlqk_fraction(n, adj, mc)
    print(f"{name}: |MComp|={len(mc)}, exact M-Comp Plain WLQK = {val}")

# 2. Check if val_MComp_WLQK < val_AllQK_WLQK can happen on alpha(D) <= 2!
def is_alpha2(n, adj):
    undir = [0] * n
    for u in range(n):
        undir[u] |= adj[u]
        for v in range(n):
            if (adj[u] >> v) & 1: undir[v] |= (1 << u)
    for i in range(n):
        for j in range(i + 1, n):
            if (undir[i] >> j) & 1: continue
            for k in range(j + 1, n):
                if not ((undir[i] >> k) & 1) and not ((undir[j] >> k) & 1):
                    return False
    return True

random.seed(42)
sep_found = 0
tested_a2 = 0
for n in range(6, 10):
    for _ in range(150):
        # Build alpha<=2 digraph by starting from tournament and removing edges
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if random.random() < 0.5: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        # remove some edges preserving alpha<=2
        for _ in range(n * 2):
            u = random.randrange(n); v = random.randrange(n)
            if u == v: continue
            ou, ov = adj[u], adj[v]
            adj[u] &= ~(1 << v); adj[v] &= ~(1 << u)
            if not is_alpha2(n, adj):
                adj[u], adj[v] = ou, ov
        # check source-free
        if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
            continue
        tested_a2 += 1
        qks = get_qks(n, adj)
        mc = get_mcomp(n, adj)
        if len(mc) < len(qks):
            v_all = exact_wlqk_fraction(n, adj, qks)
            v_mc = exact_wlqk_fraction(n, adj, mc)
            if v_mc < v_all:
                sep_found += 1
                if sep_found <= 3:
                    print(f"alpha<=2 SEPARATION! n={n}: val_MComp={v_mc} < val_AllQK={v_all}, |MC|={len(mc)} < |QK|={len(qks)}, adj={adj}")
print(f"alpha<=2 separation test: tested={tested_a2}, separations={sep_found}")

# 3. Test Delta^+(D) <= 2 M-Comp Plain WLQK
min_dp2 = Fraction(1, 1)
min_g_dp2 = None
tested_dp2 = 0
for allow_dig in [False, True]:
    for n in range(5, 10):
        for _ in range(40):
            adj = [0] * n
            for u in range(n):
                deg = random.choice([1, 2, 2])
                cands = [v for v in range(n) if v != u]
                random.shuffle(cands)
                cnt = 0
                for v in cands:
                    if not allow_dig and ((adj[v] >> u) & 1): continue
                    adj[u] |= (1 << v); cnt += 1
                    if cnt == deg: break
            if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
                continue
            mc = get_mcomp(n, adj)
            val = exact_wlqk_fraction(n, adj, mc)
            tested_dp2 += 1
            if val < min_dp2:
                min_dp2 = val; min_g_dp2 = (allow_dig, n, adj)
print(f"Delta^+<=2 M-Comp WLQK: tested={tested_dp2}, min_val={min_dp2} ({float(min_dp2):.5f}), example={min_g_dp2}")

# 4. Verify Theorem 3.1 constructive decomposition V = S u A1 u A2 on 500 random Delta^-<=2 digraphs
def has_directed_cycle(n, adj, verts):
    mask = 0
    for v in verts: mask |= (1 << v)
    in_deg = {v: 0 for v in verts}
    for u in verts:
        for v in verts:
            if (adj[u] >> v) & 1: in_deg[v] += 1
    q = [v for v in verts if in_deg[v] == 0]
    cnt = 0
    while q:
        u = q.pop(); cnt += 1
        for v in verts:
            if (adj[u] >> v) & 1:
                in_deg[v] -= 1
                if in_deg[v] == 0: q.append(v)
    return cnt < len(verts)

def decompose_delta_minus_2(n, adj):
    # Peel vertices with d^- <= 1 or d^+ <= 1
    alive = set(range(n))
    stack = []
    while True:
        found = None
        for v in sorted(alive):
            din = sum(1 for u in alive if (adj[u] >> v) & 1)
            dout = sum(1 for w in alive if (adj[v] >> w) & 1)
            if din <= 1:
                found = (v, 'in'); break
            if dout <= 1:
                found = (v, 'out'); break
        if found is None:
            break
        v, kind = found
        alive.remove(v)
        stack.append((v, kind))
    # Remaining `alive` is a disjoint union of 2-in-reg, 2-out-reg components!
    # Find weak components of `alive`
    undir = {u: set() for u in alive}
    for u in alive:
        for v in alive:
            if (adj[u] >> v) & 1:
                undir[u].add(v); undir[v].add(u)
    seen = set()
    S = set()
    A1, A2 = set(), set()
    for start in sorted(alive):
        if start in seen: continue
        comp = []
        st = [start]; seen.add(start)
        while st:
            u = st.pop(); comp.append(u)
            for w in undir[u]:
                if w not in seen: seen.add(w); st.append(w)
        # Check if symmetric odd cycle
        is_sym = all(((adj[u] >> v) & 1) == ((adj[v] >> u) & 1) for u in comp for v in comp)
        if is_sym and len(comp) % 2 == 1:
            S.update(comp)
        else:
            # Find 2-acyclic coloring of comp (brute force for small comp <= 12)
            k = len(comp)
            found_col = False
            for mask in range(1 << (k - 1)):
                c1 = [comp[i] for i in range(k) if (mask >> i) & 1]
                c2 = [comp[i] for i in range(k) if not ((mask >> i) & 1)]
                if not has_directed_cycle(n, adj, c1) and not has_directed_cycle(n, adj, c2):
                    A1.update(c1); A2.update(c2)
                    found_col = True; break
            assert found_col, f"Failed 2-acyclic on non-C_odd comp {comp}"
    # Rebuild stack
    for v, kind in reversed(stack):
        if kind == 'in':
            # Put v in A1 or A2 that has no in-neighbor of v (note: S has no in-arcs from outside,
            # wait: v could have an in-neighbor in S! So check A1 vs A2!)
            # Wait: in our Theorem 3.1, S is kept separate, so v goes into A1 or A2!
            # Since v has <= 1 in-neighbor in alive (S u A1 u A2), at least one of A1, A2 has 0 in-neighbors of v!
            in_A1 = any((adj[u] >> v) & 1 for u in A1)
            if not in_A1: A1.add(v)
            else: A2.add(v)
        else:
            out_A1 = any((adj[v] >> w) & 1 for w in A1)
            if not out_A1: A1.add(v)
            else: A2.add(v)
    # Verify: S has NO in-arcs from V\S, A1 is acyclic, A2 is acyclic!
    assert not has_directed_cycle(n, adj, A1), "A1 has cycle!"
    assert not has_directed_cycle(n, adj, A2), "A2 has cycle!"
    for u in (A1 | A2):
        for s in S:
            assert not ((adj[u] >> s) & 1), "Arc entering S!"
    return S, A1, A2

decomp_ok = 0
s_nonempty = 0
for allow_dig in [False, True]:
    for n in range(4, 11):
        for _ in range(50):
            adj = [0] * n
            for v in range(n):
                deg = random.choice([1, 2, 2])
                cands = [u for u in range(n) if u != v]
                random.shuffle(cands)
                cnt = 0
                for u in cands:
                    if not allow_dig and ((adj[v] >> u) & 1): continue
                    adj[u] |= (1 << v); cnt += 1
                    if cnt == deg: break
            S, A1, A2 = decompose_delta_minus_2(n, adj)
            decomp_ok += 1
            if S: s_nonempty += 1
print(f"Theorem 3.1 decomposition verified: {decomp_ok}/{decomp_ok} passed (S nonempty in {s_nonempty} cases)")
