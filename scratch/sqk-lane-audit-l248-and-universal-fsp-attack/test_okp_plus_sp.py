import random
from probe_targets import make_graph, all_qks, solve_fsp_mw

def is_okp_small(n, out_m, subset_mask):
    # Check every non-empty submask has an out-kernel
    sub = subset_mask
    while sub:
        # find an independent set K <= sub with N+[K] >= sub
        verts = [v for v in range(n) if sub & (1 << v)]
        found = False
        k_n = len(verts)
        for m in range(1, 1 << k_n):
            kmask = 0
            for i in range(k_n):
                if m & (1 << i): kmask |= 1 << verts[i]
            # check indep & 1-dom
            indep = True
            n1 = kmask
            tmp = kmask
            while tmp:
                lb = tmp & -tmp
                u = lb.bit_length() - 1
                if out_m[u] & kmask:
                    indep = False
                    break
                n1 |= out_m[u]
                tmp ^= lb
            if indep and (n1 & sub) == sub:
                found = True
                break
        if not found:
            return False
        sub = (sub - 1) & subset_mask
    return True

def run_test():
    rng = random.Random(31415)
    fails_d2 = 0
    fails_fsp = 0
    min_fsp = 999.0
    tested = 0
    for t in range(300):
        n = rng.randint(6, 10)
        a_sz = rng.randint(1, 4)
        b_sz = n - a_sz
        if b_sz < 2: continue
        # Build B = {a_sz .. n-1} as Two-KP SF
        b1 = b_sz // 2
        B1 = list(range(a_sz, a_sz + b1))
        B2 = list(range(a_sz + b1, n))
        edges = []
        for grp in (B1, B2):
            for i in range(len(grp)):
                for j in range(i + 1, len(grp)):
                    if rng.random() < 0.6: edges.append((grp[i], grp[j]))
        for u in B1:
            for v in B2:
                if rng.random() < 0.45: edges.append((u, v))
                if rng.random() < 0.45: edges.append((v, u))
        # Make B SF
        om, im = make_graph(n, edges)
        for v in range(a_sz, n):
            if im[v] == 0:
                u = rng.choice(B2 if v in B1 else B1)
                edges.append((u, v))
                om[u] |= 1 << v; im[v] |= 1 << u
        # Build A = {0..a_sz-1} as OKP (acyclic + optional digons on pairs)
        for i in range(a_sz):
            for j in range(i + 1, a_sz):
                if rng.random() < 0.4: edges.append((i, j))
        # Random cross-arcs A <-> B (including digons and sinks!)
        for u in range(a_sz):
            for v in range(a_sz, n):
                if rng.random() < 0.35: edges.append((u, v))
                if rng.random() < 0.35: edges.append((v, u))
        om, im = make_graph(n, edges)
        for v in range(a_sz):
            if im[v] == 0:
                u = rng.choice([x for x in range(n) if x != v])
                edges.append((u, v))
                om[u] |= 1 << v; im[v] |= 1 << u
        if not is_okp_small(n, om, (1 << a_sz) - 1):
            continue
        tested += 1
        qks = all_qks(n, om, im)
        d2 = any((qks[i][0] & qks[j][0]) == 0 for i in range(len(qks)) for j in range(i+1, len(qks)))
        if not d2:
            fails_d2 += 1
            print("D2 FAIL!", n, a_sz, edges)
        m, _ = solve_fsp_mw(n, qks, 1000)
        min_fsp = min(min_fsp, m)
        if m < -1e-4:
            fails_fsp += 1
    print(f"OKP + SF Two-KP ({tested} trials): fails_D2={fails_d2}, fails_FSP={fails_fsp}, min_FSP_margin={min_fsp:+.4f}")

run_test()
