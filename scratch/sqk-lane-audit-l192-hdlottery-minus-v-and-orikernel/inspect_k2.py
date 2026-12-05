import random, itertools

def enum_qks(n, out, inn, allowed=None):
    if allowed is None: allowed = list(range(n))
    full = set(range(n))
    npp = [set([u]) | out[u] | set().union(*(out[w] for w in out[u])) for u in range(n)]
    qks = []
    def dfs(idx, cur, forbid, cov):
        if cov == full:
            qks.append(frozenset(cur))
        if idx == len(allowed): return
        rem = set(cov)
        for i in range(idx, len(allowed)):
            u = allowed[i]
            if u not in forbid: rem |= npp[u]
        if rem != full: return
        for i in range(idx, len(allowed)):
            u = allowed[i]
            if u not in forbid:
                dfs(i + 1, cur | {u}, forbid | {u} | out[u] | inn[u], cov | npp[u])
    dfs(0, set(), set(), set())
    return qks

def is_qk_of_sub(S, verts, out):
    # check if S (subset of verts) is a QK of D[verts]
    out_sub = {u: out[u] & verts for u in verts}
    cov = set(S)
    for u in S:
        cov |= out_sub[u]
        for w in out_sub[u]:
            cov |= out_sub[w]
    return cov == verts

random.seed(123)
tested = 0
no_qk_of_R = 0
no_hit_A_ex = None

for it in range(5000):
    n = 6 + (it % 4)
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add_e(u, v): out[u].add(v); inn[v].add(u)
    add_e(2, 0); add_e(1, 2); add_e(3, 1); add_e(0, 3); add_e(2, 3)
    for r in range(4, n):
        c = random.randrange(3)
        if c == 0: add_e(0, r)
        elif c == 1: add_e(1, r)
        else: add_e(0, r); add_e(1, r)
    for u in range(2, n):
        for v in range(u + 1, n):
            if v in out[u] or u in out[v]: continue
            if random.random() < 0.65:
                if random.randrange(2): add_e(u, v)
                else: add_e(v, u)
    if any(len(inn[u]) == 0 for u in range(n)): continue
    tested += 1
    R = set(range(2, n))
    qks_disj = enum_qks(n, out, inn, list(range(2, n)))
    assert len(qks_disj) > 0, "COUNTEREXAMPLE!"
    # Check if at least one is a QK of D[R]
    if not any(is_qk_of_sub(Q, R, out) for Q in qks_disj):
        no_qk_of_R += 1
    # Check if none hits A1 u A2
    A = inn[0] | inn[1]
    if no_hit_A_ex is None and not any(Q & A for Q in qks_disj):
        no_hit_A_ex = (n, out, inn, qks_disj)

print(f"tested={tested}, no_qk_of_R={no_qk_of_R}")
if no_hit_A_ex:
    n, out, inn, qks_disj = no_hit_A_ex
    print("Example where NO disjoint QK hits A1 u A2: n =", n)
    print("  A1 =", inn[0], "A2 =", inn[1])
    print("  out =", [sorted(list(s)) for s in out])
    print("  qks_disj =", [sorted(list(q)) for q in qks_disj])
