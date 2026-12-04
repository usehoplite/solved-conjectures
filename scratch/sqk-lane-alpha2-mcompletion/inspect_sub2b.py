# Inspect n=5 oriented alpha<=2 digraphs where S* = argmax_{S in I(D)} |N^+[S]| is NOT a QK
pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
shown = 0
not_in_mcomp = 0
total_a2 = 0

for code in range(59049):
    out = [0] * 5
    adj = [0] * 5
    tmp = code
    for u, v in pairs:
        s = tmp % 3
        tmp //= 3
        if s == 1:
            out[u] |= (1 << v); adj[u] |= (1 << v); adj[v] |= (1 << u)
        elif s == 2:
            out[v] |= (1 << u); adj[u] |= (1 << v); adj[v] |= (1 << u)
    # check alpha<=2
    is_a2 = True
    for i in range(5):
        non_i = 31 & ~adj[i] & ~(1 << i)
        for j in range(i + 1, 5):
            if (non_i >> j) & 1:
                if non_i & ~adj[j] & ~((1 << (j + 1)) - 1):
                    is_a2 = False; break
        if not is_a2: break
    if not is_a2: continue
    total_a2 += 1

    npl = [out[u] | (1 << u) for u in range(5)]
    npp = [0] * 5
    for u in range(5):
        r = npl[u]
        for v in range(5):
            if (out[u] >> v) & 1: r |= out[v]
        npp[u] = r

    # Check if any 2-vertex QK {u, v} is NOT in M-Completion(D)
    for u in range(5):
        for v in range(u + 1, 5):
            if (adj[u] >> v) & 1: continue
            if (npp[u] | npp[v]) == 31:
                # check if v is king of D[M(u)] or u is king of D[M(v)]
                mu = 31 & ~adj[u] & ~(1 << u)
                mv = 31 & ~adj[v] & ~(1 << v)
                def is_king_sub(x, sub):
                    ox = out[x] & sub
                    r = (1 << x) | ox
                    for y in range(5):
                        if (ox >> y) & 1: r |= (out[y] & sub)
                    return r == sub
                if not is_king_sub(v, mu) and not is_king_sub(u, mv):
                    not_in_mcomp += 1

    # Find S* = argmax |N^+[S]| over IS of size <= 2
    best_cov = -1
    best_S = None
    for u in range(5):
        c = bin(npl[u]).count('1')
        if c > best_cov: best_cov = c; best_S = (u,)
        for v in range(u + 1, 5):
            if (adj[u] >> v) & 1: continue
            c2 = bin(npl[u] | npl[v]).count('1')
            if c2 > best_cov: best_cov = c2; best_S = (u, v)

    cov2 = 0
    for u in best_S: cov2 |= npp[u]
    if cov2 != 31 and shown < 3:
        # Check if ALL argmax S are non-QK!
        all_argmax_nonqk = True
        for u in range(5):
            if bin(npl[u]).count('1') == best_cov and npp[u] == 31:
                all_argmax_nonqk = False
            for v in range(u + 1, 5):
                if (adj[u] >> v) & 1: continue
                if bin(npl[u] | npl[v]).count('1') == best_cov and (npp[u] | npp[v]) == 31:
                    all_argmax_nonqk = False
        if not all_argmax_nonqk:
            continue
        shown += 1
        Z = [x for x in range(5) if not ((cov2 >> x) & 1)]
        cov1 = 0
        for u in best_S: cov1 |= npl[u]
        A = [x for x in range(5) if (cov1 >> x) & 1]
        print(f"=== Example {shown} (code={code}): S*={best_S}, A=N+[S*]={A}, Z={Z} ===")
        for i in range(5):
            outs = [j for j in range(5) if (out[i] >> j) & 1]
            print(f"  {i}: out={outs}")
        # Print all QKs
        qks = []
        for u in range(5):
            if npp[u] == 31: qks.append(((u,), bin(npl[u]).count('1')))
            for v in range(u + 1, 5):
                if (adj[u] >> v) & 1: continue
                if (npp[u] | npp[v]) == 31:
                    qks.append(((u, v), bin(npl[u] | npl[v]).count('1')))
        print(f"  All QKs (set, |N+|): {qks}")

print(f"Total alpha<=2 at n=5: {total_a2}, 2-vtx QKs not in M-Completion: {not_in_mcomp}")
