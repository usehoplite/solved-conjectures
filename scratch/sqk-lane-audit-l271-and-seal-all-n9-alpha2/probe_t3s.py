import random
from fractions import Fraction
from probe_basics import get_qks, exact_wlqk_lp

def has_domination(n, adj):
    # Check if N^-[u] <= N^-[v] for some u != v
    in_m = [1 << u for u in range(n)]
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_m[v] |= (1 << u)
    for u in range(n):
        for v in range(n):
            if u != v and (in_m[u] & in_m[v]) == in_m[u]:
                return (u, v)
    return None

def check_is_max_residual(n, adj, w, is_t3=True):
    # Find independent set J* maximizing (w(N^+[J]), |N^+[J]|)
    best_key = None
    best_J = None
    best_n1 = None
    # alpha <= 2 so size 1 or 2
    for u in range(n):
        n1 = (1 << u) | adj[u]
        val = sum(w[x] for x in range(n) if (n1 >> x) & 1)
        key = (val, n1.bit_count())
        if best_key is None or key > best_key:
            best_key = key; best_J = (u,); best_n1 = n1
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1): continue
            n1 = (1 << u) | (1 << v) | adj[u] | adj[v]
            val = sum(w[x] for x in range(n) if (n1 >> x) & 1)
            key = (val, n1.bit_count())
            if key > best_key:
                best_key = key; best_J = (u, v); best_n1 = n1
    # Compute U = V \ (N^+[J*] u N^{++}(J*))
    n2 = best_n1
    for u in range(n):
        if (best_n1 >> u) & 1:
            n2 |= adj[u]
    U = ((1 << n) - 1) ^ n2
    return best_J, best_key[0], U

# Test 1000 random T3 u S (n = 7, 8, 9) and C3 u S (n = 7, 8)
rng = random.Random(274)
for name, is_t3 in [("T3 u S", True), ("C3 u S", False)]:
    u_in_s_fails = 0
    non_qk_jstar = 0
    no_dom_non_qk = 0
    min_ratio = Fraction(10, 1)
    cases = {}
    for trial in range(600):
        n = rng.choice([6, 7, 8])
        adj = [0] * n
        # H = {0, 1, 2}
        if is_t3:
            adj[0] |= (1<<1)|(1<<2)
            adj[1] |= (1<<2)
        else:
            adj[0] |= (1<<1); adj[1] |= (1<<2); adj[2] |= (1<<0)
        # S = {3..n-1} tournament
        for u in range(3, n):
            for v in range(u + 1, n):
                if rng.random() < 0.5: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        # Cross H <-> S: 0=none, 1=h->s, 2=s->h
        for h in range(3):
            for s in range(3, n):
                r = rng.random()
                if r < 0.35: adj[h] |= (1 << s)
                elif r < 0.70: adj[s] |= (1 << h)
        # Compute exact worst-case w for WLQK!
        qks = get_qks(n, adj)
        t, w, _ = exact_wlqk_lp(n, [c for _, c in qks])
        ratio = t / Fraction(n + 1, 2 * n)
        if ratio < min_ratio:
            min_ratio = ratio
        # Check IS-maximizer under worst-case w!
        J, val, U = check_is_max_residual(n, adj, w, is_t3)
        if U != 0:
            non_qk_jstar += 1
            if len(J) == 2 and (U >> 3) != 0:
                u_in_s_fails += 1
            dom = has_domination(n, adj)
            if dom is None:
                no_dom_non_qk += 1
                u_list = tuple(i for i in range(n) if (U >> i) & 1)
                j_type = (len(J), tuple(x if x < 3 else 3 for x in J), tuple(x if x < 3 else 3 for x in u_list))
                cases[j_type] = cases.get(j_type, 0) + 1
    print(f"{name}: 600 trials, min_t/((n+1)/2n)={min_ratio}, non_qk_J*={non_qk_jstar}, no_dom_non_qk={no_dom_non_qk}, U_in_S_for_size2_fails={u_in_s_fails}")
    print(f"  no_dom cases (|J*|, J*_type, U_type): {cases}")
