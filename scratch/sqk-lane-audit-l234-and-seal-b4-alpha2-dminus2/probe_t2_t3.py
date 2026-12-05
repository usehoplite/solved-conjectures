import random
from fractions import Fraction

def is_indep(adj, S):
    for u in S:
        for v in S:
            if u != v and v in adj[u]:
                return False
    return True

def n_plus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return res

def n_plus2_closed(adj, S):
    n1 = n_plus_closed(adj, S)
    res = set(n1)
    for u in n1:
        res |= adj[u]
    return res

def all_qks(n, adj):
    V = set(range(n))
    qks = []
    for u in range(n):
        if n_plus2_closed(adj, {u}) == V:
            qks.append(frozenset([u]))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                if n_plus2_closed(adj, {u, v}) == V:
                    qks.append(frozenset([u, v]))
    return qks

def has_alpha_le_2(n, adj):
    for u in range(n):
        for v in range(u + 1, n):
            if v in adj[u] or u in adj[v]:
                continue
            for w in range(v + 1, n):
                if w not in adj[u] and u not in adj[w] and w not in adj[v] and v not in adj[w]:
                    return False
    return True

def build_hostile_b4_c4(n, rng, z0_eq_z1=False):
    for _ in range(200):
        adj = {i: set() for i in range(n)}
        adj[0].add(1); adj[1].add(2); adj[2].add(3); adj[3].add(0)
        z0 = 4
        if z0_eq_z1:
            for b in [0, 1, 2, 3]:
                if rng.random() < 0.7:
                    adj[z0].add(b)
            if 0 not in adj[z0] and 2 not in adj[z0]:
                adj[z0].add(rng.choice([0, 2]))
            if 1 not in adj[z0] and 3 not in adj[z0]:
                adj[z0].add(rng.choice([1, 3]))
            start_rest = 5
        else:
            z1 = 5
            for z in [z0, z1]:
                for b in [0, 1, 2, 3]:
                    if rng.random() < 0.65:
                        adj[z].add(b)
                if 0 not in adj[z] and 2 not in adj[z]:
                    adj[z].add(rng.choice([0, 2]))
                if 1 not in adj[z] and 3 not in adj[z]:
                    adj[z].add(rng.choice([1, 3]))
            r = rng.random()
            if r < 0.35:
                adj[z0].add(z1)
            elif r < 0.7:
                adj[z1].add(z0)
            start_rest = 6

        for u in range(start_rest, n):
            role = rng.choice(["R0", "S0", "AK"])
            if role == "R0":
                adj[u].add(z0)
                if z0_eq_z1:
                    for b in [0, 1, 2, 3]:
                        if rng.random() < 0.7: adj[u].add(b)
                    if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0, 2]))
                    if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1, 3]))
                else:
                    for b in [0, 2]:
                        if rng.random() < 0.6: adj[u].add(b)
                    if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0, 2]))
                    for b in [1, 3]:
                        c = rng.random()
                        if c < 0.4: adj[u].add(b)
                        elif c < 0.8: adj[b].add(u)
            elif role == "S0":
                for b in [0, 1, 2, 3]:
                    c = rng.random()
                    if c < 0.5: adj[u].add(b)
                    elif c < 0.9: adj[b].add(u)
            else:
                adj[z0].add(u)
                if rng.random() < 0.2: adj[u].add(z0)
                for b in [0, 1, 2, 3]:
                    c = rng.random()
                    if c < 0.45: adj[u].add(b)
                    elif c < 0.85: adj[b].add(u)

        K_rest = list(range(5, n))
        for i in range(len(K_rest)):
            for j in range(i + 1, len(K_rest)):
                u, v = K_rest[i], K_rest[j]
                c = rng.random()
                if c < 0.4: adj[u].add(v)
                elif c < 0.8: adj[v].add(u)
                elif c < 0.9: adj[u].add(v); adj[v].add(u)

        if not z0_eq_z1:
            for u in K_rest:
                if u != z1 and z1 in adj[u]:
                    adj[1].discard(u)
                    adj[3].discard(u)
                    if 1 not in adj[u] and 3 not in adj[u]:
                        adj[u].add(rng.choice([1, 3]))
        for u in K_rest:
            if z0 in adj[u]:
                adj[0].discard(u)
                adj[2].discard(u)
                if z0_eq_z1:
                    adj[1].discard(u)
                    adj[3].discard(u)
                if 0 not in adj[u] and 2 not in adj[u]:
                    adj[u].add(rng.choice([0, 2]))
                if z0_eq_z1 and 1 not in adj[u] and 3 not in adj[u]:
                    adj[u].add(rng.choice([1, 3]))

        V = set(range(n))
        if any(not any(v in adj[u] for u in range(n)) for v in range(n)):
            continue
        if not has_alpha_le_2(n, adj):
            continue
        kings = {u for u in range(n) if n_plus2_closed(adj, {u}) == V}
        if kings != set(range(4, n)):
            continue
        if n_plus2_closed(adj, {0, 2}) == V or n_plus2_closed(adj, {1, 3}) == V:
            continue
        if z0 in n_plus2_closed(adj, {0, 2}):
            continue
        if z0_eq_z1:
            if z0 in n_plus2_closed(adj, {1, 3}):
                continue
        else:
            if 5 in n_plus2_closed(adj, {1, 3}):
                continue
        return adj
    return None

def check_5050_mix_regime(n, adj, z0=4):
    V = set(range(n))
    B = {0, 1, 2, 3}
    K = V - B
    A_K = {u for u in K if u != z0 and u in adj[z0]}
    R0 = {u for u in K if u != z0 and z0 in adj[u] and u not in adj[z0]}
    S0 = {u for u in K if u != z0 and z0 not in adj[u] and u not in adj[z0]}
    qks = all_qks(n, adj)
    qks_av = [Q for Q in qks if z0 not in Q]
    qks_hit = [Q for Q in qks if z0 in Q]
    P = sorted(V - {z0})
    w = {v: 1.0 for v in P}
    min_pure_av = 1.0
    min_half_mix = 1.0
    for it in range(150):
        tot = sum(w.values())
        best_av = max(sum(w[v] for v in n_plus_closed(adj, Q) if v in w) / tot for Q in qks_av)
        best_hit = max(sum(w[v] for v in n_plus_closed(adj, Q) if v in w) / tot for Q in qks_hit)
        best_mix = max(best_av, 0.5 * (best_av + best_hit))
        if best_av < min_pure_av:
            min_pure_av = best_av
        if best_mix < min_half_mix:
            min_half_mix = best_mix
        Q_av_star = max(qks_av, key=lambda Q: sum(w[v] for v in n_plus_closed(adj, Q) if v in w))
        cov_av = n_plus_closed(adj, Q_av_star)
        Q_hit_star = max(qks_hit, key=lambda Q: sum(w[v] for v in n_plus_closed(adj, Q) if v in w))
        cov_hit = n_plus_closed(adj, Q_hit_star)
        for v in P:
            c = 0.5 * ((1 if v in cov_av else 0) + (1 if v in cov_hit else 0))
            w[v] *= (0.85 ** c)
    return min_pure_av, min_half_mix, (len(A_K), len(R0), len(S0))

rng = random.Random(42)
n_graphs = 0
min_av_all = 1.0
min_mix_all = 1.0
av_below_half = 0
mix_below_half = 0
for trial in range(150):
    n = rng.choice([7, 8, 9, 10, 11])
    z0_eq_z1 = (trial % 3 == 0)
    adj = build_hostile_b4_c4(n, rng, z0_eq_z1=z0_eq_z1)
    if adj is None:
        continue
    n_graphs += 1
    ma, mm, sizes = check_5050_mix_regime(n, adj)
    if ma < min_av_all: min_av_all = ma
    if mm < min_mix_all: min_mix_all = mm
    if ma < 0.5 - 1e-9: av_below_half += 1
    if mm < 0.5 - 1e-9: mix_below_half += 1

print(f"Tested {n_graphs} hostile B4-C4 graphs: av<1/2={av_below_half} (min={min_av_all:.4f}), 50/50_mix<1/2={mix_below_half} (min={min_mix_all:.4f})")

def is_acyclic(verts, adj):
    indeg = {u: 0 for u in verts}
    for u in verts:
        for v in adj[u]:
            if v in indeg:
                indeg[v] += 1
    q = [u for u, d in indeg.items() if d == 0]
    cnt = 0
    while q:
        u = q.pop()
        cnt += 1
        for v in adj[u]:
            if v in indeg:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return cnt == len(verts)

def is_2_dicolorable(n, adj):
    for mask in range(1 << (n - 1)):
        c0 = {i for i in range(n) if not (mask & (1 << i))}
        c1 = set(range(n)) - c0
        if is_acyclic(c0, adj) and is_acyclic(c1, adj):
            return True
    return False

print("K3_bidir 2-dicolorable?", is_2_dicolorable(3, {0:{1,2}, 1:{0,2}, 2:{0,1}}))
