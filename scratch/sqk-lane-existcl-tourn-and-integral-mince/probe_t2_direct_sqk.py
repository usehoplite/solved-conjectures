import random
from itertools import combinations

def is_source_free(n, adj):
    indeg = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                indeg[v] += 1
    return all(d >= 1 for d in indeg)

def all_qks(n, adj, max_sz=None):
    if max_sz is None:
        max_sz = n // 2
    all_mask = (1 << n) - 1
    qks = []
    # Backtrack independent sets of size <= max_sz
    def bt(idx, cur_mask, cur_sz, forb_mask):
        # Check if cur_mask is a QK
        reach = cur_mask
        tmp = cur_mask
        while tmp:
            u = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            reach |= adj[u]
            out1 = adj[u]
            while out1:
                y = (out1 & -out1).bit_length() - 1
                out1 &= out1 - 1
                reach |= adj[y]
        if (reach & all_mask) == all_mask:
            qks.append(cur_mask)
        if cur_sz == max_sz:
            return
        for u in range(idx, n):
            if (forb_mask >> u) & 1:
                continue
            # Also forbid in-neighbors of u and out-neighbors of u
            nf = forb_mask | adj[u]
            for v in range(u + 1, n):
                if (adj[v] >> u) & 1:
                    nf |= (1 << v)
            bt(u + 1, cur_mask | (1 << u), cur_sz + 1, nf)
    bt(0, 0, 0, 0)
    return qks

def dist_from_Q(n, adj, Q, c):
    if (Q >> c) & 1:
        return 0
    tmp = Q
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        if (adj[u] >> c) & 1:
            return 1
    return 2

# Check: For random source-free digraphs D2 (n2 = 4..8, with digons & sinks) and vertex c=0,
# how often does EVERY small QK Q2 (|Q2| <= n2//2) have dist(Q2, c) == 2?
# (i.e. T01-SQK failure!)
random.seed(42)
t01_fails = 0
total_tested = 0
for n2 in range(3, 9):
    for trial in range(400):
        adj = [0] * n2
        p = random.uniform(0.2, 0.5)
        for u in range(n2):
            for v in range(n2):
                if u != v and random.random() < p:
                    adj[u] |= (1 << v)
        if not is_source_free(n2, adj):
            continue
        total_tested += 1
        qks = all_qks(n2, adj, n2 // 2)
        assert len(qks) > 0, f"SQK failed on n={n2}!"
        dists = set(dist_from_Q(n2, adj, Q, 0) for Q in qks)
        if dists == {2}:
            t01_fails += 1
            if t01_fails <= 5:
                print(f"  dist(Q, c)==2 ALWAYS on n2={n2}: adj={adj}, #qks={len(qks)}")
print(f"Tested {total_tested} source-free digraphs (n=3..8): dist==2 always count = {t01_fails}")

# Now test: If we take a 1-cut-vertex D = D1 U_c D2 with BOTH D1, D2 source-free,
# and ONLY allow Q1 in QK(D1) (|Q1|<=n1//2) and Q2 in QK(D2) (|Q2|<=n2//2) —
# check our Case (0, 2) extension: given c in Q1, can we ALWAYS find independent Q2' in D2 \ (N^+[c] U N^-(c))
# covering D2 \ N^{+,2}[c] of size <= (n2 - 1)//2?
ext_fails = 0
ext_tested = 0
for n2 in range(3, 9):
    for trial in range(500):
        adj = [0] * n2
        p = random.uniform(0.15, 0.45)
        for u in range(n2):
            for v in range(n2):
                if u != v and random.random() < p:
                    adj[u] |= (1 << v)
        if not is_source_free(n2, adj):
            continue
        ext_tested += 1
        c = 0
        # N^+[c] and N^-(c)
        out1 = adj[c]
        in1 = 0
        for u in range(n2):
            if (adj[u] >> c) & 1:
                in1 |= (1 << u)
        reach2_c = (1 << c) | out1
        tmp = out1
        while tmp:
            y = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            reach2_c |= adj[y]
        need = ((1 << n2) - 1) & ~reach2_c
        allowed = ((1 << n2) - 1) & ~((1 << c) | out1 | in1)
        # Check if there is an independent set Q2' subseteq allowed of size <= (n2-1)//2 covering need
        max_sz = (n2 - 1) // 2
        allowed_list = [u for u in range(n2) if (allowed >> u) & 1]
        found = False
        for sz in range(max_sz + 1):
            for comb in combinations(allowed_list, sz):
                # check independent
                ok = True
                for i in range(sz):
                    for j in range(i + 1, sz):
                        if ((adj[comb[i]] >> comb[j]) & 1) or ((adj[comb[j]] >> comb[i]) & 1):
                            ok = False
                            break
                    if not ok: break
                if not ok: continue
                r = 0
                for u in comb:
                    r |= (1 << u) | adj[u]
                    o1 = adj[u]
                    while o1:
                        y = (o1 & -o1).bit_length() - 1
                        o1 &= o1 - 1
                        r |= adj[y]
                if (need & ~r) == 0:
                    found = True
                    break
            if found: break
        if not found:
            ext_fails += 1
            if ext_fails <= 3:
                # Check if D2 has a QK with dist <= 1 to c!
                qks = all_qks(n2, adj, n2 // 2)
                dists = set(dist_from_Q(n2, adj, Q, 0) for Q in qks)
                print(f"  Case (0,2) direct-avoid-N[c] failed on n2={n2}, dists_of_QKs(D2)={dists}, adj={adj}")
print(f"Case (0,2) avoid-N[c] tested {ext_tested}: fails={ext_fails}")
