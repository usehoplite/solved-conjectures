def safe_s0_bound(n, out, inn, I):
    I_set = set(I)
    NpI = set(I_set)
    for u in I_set:
        NpI |= out[u]
    R = set(range(n)) - NpI
    S0 = {x for x in R if not (inn[x] & R) and not (out[x] & R)}
    S0_safe = set(S0)
    while True:
        R_act = R - S0_safe
        I_safe = {u for u in I_set if not (inn[u] & R_act)}
        reach2_Isafe = set()
        for u in I_safe:
            for y in out[u]:
                reach2_Isafe |= out[y]
        new_safe = {s for s in S0_safe if s in reach2_Isafe}
        if new_safe == S0_safe:
            break
        S0_safe = new_safe
    S0_rem = S0 - S0_safe
    num = n + len(I_set) - (len(NpI) - len(I_set)) + len(S0_rem) - len(S0_safe)
    return num // 2, num - n, len(S0_safe), len(S0_rem)

def check_acyclic(verts, out):
    vset = set(verts)
    indeg = {u: 0 for u in vset}
    for u in vset:
        for w in out[u]:
            if w in vset:
                indeg[w] += 1
    q = [u for u, d in indeg.items() if d == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for w in out[u]:
            if w in vset:
                indeg[w] -= 1
                if indeg[w] == 0:
                    q.append(w)
    return seen == len(vset)

def build_circ_t(k, m, leaf_shift):
    t = (k - 1) // 2
    n = k + k * m
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, v):
        out[u].add(v)
        inn[v].add(u)
    for i in range(k):
        for d in range(1, t + 1):
            add(i, (i + d) % k)
    for i in range(k):
        nxt = (i + leaf_shift) % k
        for j in range(m):
            leaf = k + i * m + j
            add(i, leaf)
            add(leaf, nxt)
    return n, out, inn

for k in [7, 9, 11]:
    for leaf_shift in [-1, 1]:
        for m in [3, 4, 5]:
            n, out, inn = build_circ_t(k, m, leaf_shift)
            t = (k - 1) // 2
            A1 = list(range(1, t + 1)) + [k + i * m + j for i in ([0] + list(range(t + 1, k))) for j in range(m)]
            A2 = list(range(t + 1, k)) + [k + i * m + j for i in range(1, t + 1) for j in range(m)]
            is_2acyc = check_acyclic(A1, out) and check_acyclic(A2, out)

            r = 0
            Nm_r = {r} | inn[r]
            half = n // 2
            best1 = (10**9, None)
            best2 = (10**9, None)
            reps = list(range(k))
            for i in range(k):
                reps.append(k + i * m)
                if m >= 2:
                    reps.append(k + i * m + 1)
            Nm_r_reps = [w for w in reps if w in Nm_r]
            for w in Nm_r_reps:
                b, d, ss, sr = safe_s0_bound(n, out, inn, [w])
                if b < best1[0]: best1 = (b, (w, d, ss, sr))
                for x in reps:
                    if x == w or x in out[w] or x in inn[w]: continue
                    b2, d2, ss2, sr2 = safe_s0_bound(n, out, inn, [w, x])
                    if b2 < best2[0]: best2 = (b2, ((w, x), d2, ss2, sr2))
            print(f"k={k} sh={leaf_shift:+d} m={m} (n={n}, half={half}, 2acyc+1v={is_2acyc}): "
                  f"best1={best1[0]} {best1[1]} | best2={best2[0]} {best2[1]}")
