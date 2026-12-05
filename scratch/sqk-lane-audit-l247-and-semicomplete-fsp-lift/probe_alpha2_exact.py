import random
from fractions import Fraction

def get_qks_alpha2(n, out_adj):
    qks = []
    for u in range(n):
        n1 = {u} | out_adj[u]
        n2 = set(n1)
        for x in n1: n2 |= out_adj[x]
        if len(n2) == n: qks.append((u,))
    for u in range(n):
        for v in range(u+1, n):
            if v in out_adj[u] or u in out_adj[v]: continue
            n1 = {u, v} | out_adj[u] | out_adj[v]
            n2 = set(n1)
            for x in n1: n2 |= out_adj[x]
            if len(n2) == n: qks.append((u, v))
    return qks

def min_cov_mwu(n, out_adj, qks, iters=600):
    m = len(qks)
    if m == 0: return 0.0
    covs = [set(q) | set().union(*(out_adj[u] for u in q)) for q in qks]
    w = [1.0 / n] * n
    p_sum = [0.0] * m
    eta = 0.2
    for _ in range(iters):
        best_j = max(range(m), key=lambda j: sum(w[i] for i in covs[j]))
        p_sum[best_j] += 1.0
        n1 = covs[best_j]
        s = 0.0
        for i in range(n):
            if i in n1: w[i] *= (1.0 - eta)
            s += w[i]
        for i in range(n): w[i] /= s
    v_cov = [0.0] * n
    for j, cnt in enumerate(p_sum):
        if cnt:
            prob = cnt / iters
            for i in covs[j]: v_cov[i] += prob
    return min(v_cov)

# Adversarial SA search for low min_cov on alpha<=2 digraphs (n=5..10)
rng = random.Random(2026)
best_overall = 1.0
best_g = None
for trial in range(40):
    n = rng.randint(5, 9)
    # Start with complement of a triangle-free graph (e.g., C5, K_{a,b}, etc.)
    # Actually start with tournament and mutate
    undir = [[i != j for j in range(n)] for i in range(n)]
    out = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if rng.random() < 0.5: out[i].add(j)
            else: out[j].add(i)
    cur_val = min_cov_mwu(n, out, get_qks_alpha2(n, out), 200)
    for step in range(120):
        u = rng.randrange(n); v = rng.randrange(n)
        if u == v: continue
        old_uv = v in out[u]; old_vu = u in out[v]
        # mutate edge (u,v) among 4 states: u->v, v->u, digon, non-edge (if alpha<=2)
        choices = [(True, False), (False, True), (True, True)]
        # check if non-edge keeps alpha<=2
        can_del = True
        for w in range(n):
            if w != u and w != v:
                if (w not in out[u] and u not in out[w]) and (w not in out[v] and v not in out[w]):
                    can_del = False; break
        if can_del:
            choices.append((False, False))
        nuv, nvu = rng.choice(choices)
        if nuv: out[u].add(v)
        else: out[u].discard(v)
        if nvu: out[v].add(u)
        else: out[v].discard(u)
        qks = get_qks_alpha2(n, out)
        val = min_cov_mwu(n, out, qks, 200)
        if val <= cur_val + 0.005:
            cur_val = val
            if val < best_overall:
                best_overall = val
                best_g = (n, [sorted(s) for s in out])
        else:
            if old_uv: out[u].add(v)
            else: out[u].discard(v)
            if old_vu: out[v].add(u)
            else: out[v].discard(u)

print(f"SA over 4,800 alpha<=2 mutations: best_overall={best_overall:.6f}")
if best_g:
    n, adj = best_g
    qks = get_qks_alpha2(n, [set(s) for s in adj])
    val_hi = min_cov_mwu(n, [set(s) for s in adj], qks, 2000)
    print(f"Best n={n}, refined MWU={val_hi:.6f}, adj={adj}")
