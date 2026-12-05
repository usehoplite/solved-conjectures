import random
from fractions import Fraction
from explore_t1_t2 import solve_lp_exact

def test_abstract_forbidden(n, forbidden_pairs, trials=1000, seed=123):
    rng = random.Random(seed)
    fails = 0
    for t in range(trials):
        und = [[False]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1, n):
                if (i, j) in forbidden_pairs: continue
                # bias towards sparser graphs (more non-edges) to stress test!
                if rng.random() < 0.60:
                    und[i][j] = und[j][i] = True
        # repair alpha<=2 without adding edges in forbidden_pairs
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]: continue
                for k in range(j+1, n):
                    if not und[i][k] and not und[j][k]:
                        cands = [e for e in [(i,j),(i,k),(j,k)] if e not in forbidden_pairs]
                        if not cands:
                            # impossible if forbidden_pairs contains a triangle
                            return -1
                        a, b = rng.choice(cands)
                        und[a][b] = und[b][a] = True
        adj = [0]*n
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]:
                    r = rng.random()
                    if r < 0.48: adj[i] |= (1 << j)
                    elif r < 0.96: adj[j] |= (1 << i)
                    else:
                        adj[i] |= (1 << j)
                        adj[j] |= (1 << i)
        iss = []
        for i in range(n):
            iss.append((i,))
            for j in range(i+1, n):
                if not und[i][j] and (i, j) not in forbidden_pairs:
                    iss.append((i, j))
        k = len(iss)
        c = [0]*k + [1]
        A_ub = [[1]*k + [0]]
        b_ub = [1]
        for v in range(n):
            row = [0]*k + [1]
            for idx, I in enumerate(iss):
                cov = 0
                for u in I: cov |= (1 << u) | adj[u]
                if (cov >> v) & 1: row[idx] = -1
            A_ub.append(row)
            b_ub.append(0)
        st, val, _ = solve_lp_exact(c, A_ub, b_ub)
        if val < Fraction(1, 2):
            fails += 1
            if fails <= 2:
                print(f"  ABSTRACT FAIL n={n} forb={forbidden_pairs} t={val} adj={adj}")
    print(f"Abstract n={n} forb={sorted(forbidden_pairs)}: {fails}/{trials} fails")

print("=== Abstract 1 forbidden pair {(0,1)} ===")
for n in [5, 6, 7]:
    test_abstract_forbidden(n, {(0, 1)}, trials=400, seed=10+n)

print("=== Abstract 2 forbidden pairs {(0,2),(1,2)} (K2+K1) ===")
for n in [5, 6, 7]:
    test_abstract_forbidden(n, {(0, 2), (1, 2)}, trials=400, seed=20+n)

# Now test REAL source-free alpha<=2 digraphs with |B|=3 (shapes P3 and K2+K1)
def get_kings_and_qks(n, adj):
    all_mask = (1 << n) - 1
    kings = []
    for u in range(n):
        r1 = (1 << u) | adj[u]
        r2 = r1
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            r2 |= adj[v]
            m ^= lsb
        if r2 == all_mask:
            kings.append(u)
    # enumerate all QKs (size <= 2 since alpha<=2)
    qks = []
    for u in kings:
        qks.append((u,))
    for u in range(n):
        for v in range(u+1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            r1 = (1 << u) | (1 << v) | adj[u] | adj[v]
            r2 = r1
            m = adj[u] | adj[v]
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                r2 |= adj[w]
                m ^= lsb
            if r2 == all_mask:
                qks.append((u, v))
    return kings, qks

def check_jss(n, adj, qks):
    # Maximize t s.t. sum_Q p_Q <= 1,
    # for all v: sum_{v in N^+[Q]} p_Q >= t  => t - sum <= 0
    # for all v: sum_{v in Q} p_Q <= 1 - t   => wait: JointStrongSim is
    # Pr[v in N^+[Q]] >= 1/2 AND Pr[v in Q] <= 1/2.
    # Let's maximize t s.t. Pr[v in N^+[Q]] >= t AND 1 - Pr[v in Q] >= t!
    # That's t >= 1/2 iff JointStrongSim holds!
    k = len(qks)
    c = [0]*k + [1]
    A_ub = [[1]*k + [0]]
    b_ub = [1]
    for v in range(n):
        # t - sum_{v in N^+[Q]} p_Q <= 0
        row1 = [0]*k + [1]
        # t + sum_{v in Q} p_Q <= 1
        row2 = [0]*k + [1]
        for idx, Q in enumerate(qks):
            cov = 0
            for u in Q:
                cov |= (1 << u) | adj[u]
                if u == v:
                    row2[idx] = 1
            if (cov >> v) & 1:
                row1[idx] = -1
        A_ub.append(row1); b_ub.append(0)
        A_ub.append(row2); b_ub.append(1)
    st, val, _ = solve_lp_exact(c, A_ub, b_ub)
    return val

def screen_real_b3(target_per_shape=120, seed=999):
    rng = random.Random(seed)
    counts = {'K3': 0, 'P3': 0, 'K2+K1': 0}
    fails = {'K3': 0, 'P3': 0, 'K2+K1': 0}
    min_t = {'K3': Fraction(1), 'P3': Fraction(1), 'K2+K1': Fraction(1)}
    attempts = 0
    while min(counts['P3'], counts['K2+K1']) < target_per_shape and attempts < 80000:
        attempts += 1
        n = rng.choice([7, 8, 9, 10])
        # generate random alpha<=2 digraph biased to have ~3 non-kings
        und = [[False]*n for _ in range(n)]
        p_edge = rng.uniform(0.65, 0.90)
        for i in range(n):
            for j in range(i+1, n):
                if rng.random() < p_edge:
                    und[i][j] = und[j][i] = True
        for i in range(n):
            for j in range(i+1, n):
                if und[i][j]: continue
                for k in range(j+1, n):
                    if not und[i][k] and not und[j][k]:
                        a, b = rng.choice([(i,j),(i,k),(j,k)])
                        und[a][b] = und[b][a] = True
        adj = [0]*n
        p_digon = rng.uniform(0.0, 0.15)
        # bias vertices 0,1,2 to have lower out-degree to create non-kings
        for i in range(n):
            for j in range(i+1, n):
                if not und[i][j]: continue
                r = rng.random()
                if r < p_digon:
                    adj[i] |= (1 << j); adj[j] |= (1 << i)
                else:
                    # bias arcs INTO {0,1,2}
                    p_ij = 0.5
                    if i < 3 and j >= 3: p_ij = 0.25
                    if rng.random() < p_ij: adj[i] |= (1 << j)
                    else: adj[j] |= (1 << i)
        # check source-free
        sf = True
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                sf = False; break
        if not sf: continue
        kings, qks = get_kings_and_qks(n, adj)
        B = [v for v in range(n) if v not in kings]
        if len(B) != 3: continue
        # determine shape of B
        edges_B = 0
        for idx1 in range(3):
            for idx2 in range(idx1+1, 3):
                u, v = B[idx1], B[idx2]
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    edges_B += 1
        shape = {3: 'K3', 2: 'P3', 1: 'K2+K1'}[edges_B]
        if counts[shape] >= target_per_shape:
            continue
        val = check_jss(n, adj, qks)
        counts[shape] += 1
        if val < min_t[shape]: min_t[shape] = val
        if val < Fraction(1, 2):
            fails[shape] += 1
            print(f"REAL B=3 JSS FAIL! shape={shape} n={n} t={val} B={B} adj={adj}")
    print(f"Real |B|=3 screen (attempts={attempts}): counts={counts}, fails={fails}, min_t={min_t}")

screen_real_b3(120)
