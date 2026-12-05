import random

def has_strong_p(n, adj):
    qks = []
    for mask in range(1, 1 << n):
        Q = {i for i in range(n) if (mask >> i) & 1}
        ind = True
        for u in Q:
            if adj[u] & Q:
                ind = False
                break
        if not ind:
            continue
        cov1 = set(Q)
        for u in Q:
            cov1 |= adj[u]
        cov2 = set(cov1)
        for u in cov1:
            cov2 |= adj[u]
        if len(cov2) == n:
            qks.append((Q, cov1))
    full = set(range(n))
    for i in range(len(qks)):
        Q1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            Q2, c2 = qks[j]
            if not (Q1 & Q2) and (c1 | c2) == full:
                return True, (Q1, Q2)
    return False, None

def test_lifts():
    rng = random.Random(24203)
    results = {
        "dplus1_nodigon": [0, 0],
        "dplus1_digon": [0, 0],
        "dminus1_nodigon": [0, 0],
        "dminus1_digon": [0, 0],
    }
    examples = {}
    for trial in range(400):
        nH = rng.randint(3, 7)
        H_adj = [set() for _ in range(nH)]
        for i in range(nH):
            u = rng.randrange(nH)
            while u == i:
                u = rng.randrange(nH)
            H_adj[u].add(i)
        for i in range(nH):
            for j in range(nH):
                if i != j and rng.random() < 0.35:
                    H_adj[i].add(j)
        spH, _ = has_strong_p(nH, H_adj)
        if not spH:
            continue
        for digon in [False, True]:
            n = nH + 1
            v = nH
            adj = [set(s) for s in H_adj] + [set()]
            w = rng.randrange(nH)
            adj[v].add(w)
            in_v = [u for u in range(nH) if rng.random() < 0.4]
            if digon:
                if w not in in_v:
                    in_v.append(w)
            else:
                in_v = [u for u in in_v if u != w]
            if not in_v:
                in_v = [(w + 1) % nH]
            for u in in_v:
                adj[u].add(v)
            key = "dplus1_digon" if digon else "dplus1_nodigon"
            results[key][0] += 1
            ok, _ = has_strong_p(n, adj)
            if not ok:
                results[key][1] += 1
                if key not in examples or n < examples[key][0]:
                    examples[key] = (n, adj)
        for digon in [False, True]:
            n = nH + 1
            v = nH
            adj = [set(s) for s in H_adj] + [set()]
            u = rng.randrange(nH)
            adj[u].add(v)
            out_v = [w for w in range(nH) if rng.random() < 0.5]
            if digon:
                if u not in out_v:
                    out_v.append(u)
            else:
                out_v = [w for w in out_v if w != u]
            for w in out_v:
                adj[v].add(w)
            key = "dminus1_digon" if digon else "dminus1_nodigon"
            results[key][0] += 1
            ok, _ = has_strong_p(n, adj)
            if not ok:
                results[key][1] += 1
                if key not in examples or n < examples[key][0]:
                    examples[key] = (n, adj)
    print("[Target 3 Lift Probe (from random Strong-P H)]")
    for k, (tot, fail) in results.items():
        print(f"  {k}: tested={tot}, Strong-P fails={fail}")
        if k in examples:
            n, adj = examples[k]
            print(f"    Smallest CE found: n={n}, adj={[sorted(s) for s in adj]}")

if __name__ == "__main__":
    test_lifts()
