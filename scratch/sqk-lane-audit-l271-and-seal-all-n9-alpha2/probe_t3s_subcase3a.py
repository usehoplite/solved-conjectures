import random
from fractions import Fraction
from probe_basics import get_qks, exact_wlqk_lp

def has_domination(n, adj):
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

def is_qk(n, adj, mask):
    all_v = (1 << n) - 1
    n1 = mask
    for u in range(n):
        if (mask >> u) & 1:
            if adj[u] & mask: return False
            n1 |= adj[u]
    n2 = n1
    for u in range(n):
        if (n1 >> u) & 1:
            n2 |= adj[u]
    return n2 == all_v

# Construct adversarial T3 u S instances with:
# H = {0=h1, 1=h2, 2=h3}, y = 3 in S = {3..n-1}
# {h1, y} non-edge, {h2, y} non-edge, and U(J*) = {h1} (so no vertex of N^+[h2] u N^+[y] points to h1)
# AND no source (some x in S \ N^+[J*] points to h1), AND no in-neighborhood domination!
rng = random.Random(2740)
found = 0
lift_ok = 0
lift_fail_s = 0
qk_h1_y_ok = 0
min_t_ratio = Fraction(10, 1)

for trial in range(5000):
    n = rng.choice([7, 8, 9])
    adj = [0] * n
    adj[0] |= (1<<1)|(1<<2)
    adj[1] |= (1<<2)
    # S = {3..n-1}, y = 3
    for u in range(3, n):
        for v in range(u+1, n):
            if rng.random() < 0.5: adj[u] |= (1<<v)
            else: adj[v] |= (1<<u)
    # Cross H <-> S:
    # y=3 has non-edge to h1=0 and h2=1; random to h3=2
    r = rng.random()
    if r < 0.33: adj[2] |= (1<<3)
    elif r < 0.66: adj[3] |= (1<<2)
    for s in range(4, n):
        for h in (1, 2):
            r = rng.random()
            if r < 0.35: adj[h] |= (1<<s)
            elif r < 0.70: adj[s] |= (1<<h)
    # Enforce h1=0 in U({h2, y}): no vertex in N^+[h2] u N^+[y] points to h1
    n1_J = (1<<1) | (1<<3) | adj[1] | adj[3]
    for s in range(4, n):
        if (n1_J >> s) & 1:
            # cannot have s -> 0
            if rng.random() < 0.5: adj[0] |= (1<<s)
        else:
            r = rng.random()
            if r < 0.5: adj[s] |= (1<<0)
            elif r < 0.75: adj[0] |= (1<<s)
    # Check h1 has an in-neighbor, U({h2, y}) == {0}, and no domination
    n2_J = n1_J
    for u in range(n):
        if (n1_J >> u) & 1: n2_J |= adj[u]
    U = ((1<<n) - 1) ^ n2_J
    if U != 1: continue
    # Check no source
    has_src = False
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            has_src = True; break
    if has_src: continue
    if has_domination(n, adj) is not None: continue
    found += 1
    # Check if {h1, y} is a QK of D
    if is_qk(n, adj, (1<<0)|(1<<3)):
        qk_h1_y_ok += 1
    # Check our D - y lift!
    # Delete y=3: vertices 0..n-1 except 3
    # Check if EVERY QK Q of D-y either:
    #   (a) h1 not in Q -> Q is a QK of D with y in N^+[Q] whenever h1 in N^+[Q]
    #   (b) Q == {h1} -> {h1, y} is a QK of D
    #   (c) Q == {h1, s} -> either Q is QK of D (if s->y) or {h1, y} is QK of D!
    # Build D - y
    verts = [v for v in range(n) if v != 3]
    n_sub = n - 1
    adj_sub = [0] * n_sub
    for i, u in enumerate(verts):
        for j, v in enumerate(verts):
            if (adj[u] >> v) & 1: adj_sub[i] |= (1<<j)
    qks_sub = get_qks(n_sub, adj_sub)
    all_lift = True
    for q_sub, c_sub in qks_sub:
        # map back to D
        q_d = 0
        for i, u in enumerate(verts):
            if (q_sub >> i) & 1: q_d |= (1<<u)
        if not (q_d & 1):
            # h1 not in Q: must be QK of D!
            assert is_qk(n, adj, q_d), "BUG: h1 not in Q should ALWAYS be QK of D!"
        else:
            if q_d == 1:
                assert is_qk(n, adj, 1 | (1<<3)), "BUG: {h1,y} should ALWAYS be QK of D!"
            else:
                # Q = {h1, s}
                s = (q_d ^ 1).bit_length() - 1
                if (adj[s] >> 3) & 1:
                    assert is_qk(n, adj, q_d), "BUG: s->y should make {h1,s} QK of D!"
                else:
                    # y -> s!
                    if not is_qk(n, adj, q_d):
                        all_lift = False
    if all_lift:
        lift_ok += 1
    else:
        lift_fail_s += 1

    if found <= 100:
        qks = get_qks(n, adj)
        t, w, _ = exact_wlqk_lp(n, [c for _, c in qks])
        ratio = t / Fraction(n + 1, 2 * n)
        if ratio < min_t_ratio: min_t_ratio = ratio

print(f"Found {found} adversarial no-dom U={{h1}} T3 u S instances:")
print(f"  {{h1, y}} is QK of D: {qk_h1_y_ok}/{found}")
print(f"  Direct D-y lift (no {{h1,s}} with y->s fail): {lift_ok}/{found} (fails: {lift_fail_s})")
print(f"  Exact min t / ((n+1)/2n) over first 100: {min_t_ratio}")
