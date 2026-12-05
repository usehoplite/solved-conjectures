import random

def all_qks(n, out_adj):
    in_adj = [0] * n
    for u in range(n):
        m = out_adj[u]
        while m:
            b = m & -m
            v = b.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= b
    full = (1 << n) - 1
    qks = []
    def bt(idx, cur, forbid):
        if idx == n:
            c1 = cur
            m = cur
            while m:
                b = m & -m
                u = b.bit_length() - 1
                c1 |= out_adj[u]
                m ^= b
            c2 = c1
            m = c1
            while m:
                b = m & -m
                u = b.bit_length() - 1
                c2 |= out_adj[u]
                m ^= b
            if c2 == full:
                qks.append((cur, c1))
            return
        bt(idx + 1, cur, forbid)
        if not ((forbid >> idx) & 1):
            bt(idx + 1, cur | (1 << idx), forbid | out_adj[idx] | in_adj[idx])
    bt(0, 0, 0)
    return qks

def has_strong_p(n, out_adj):
    full = (1 << n) - 1
    qks = all_qks(n, out_adj)
    for i in range(len(qks)):
        q1, c1 = qks[i]
        for j in range(i + 1, len(qks)):
            q2, c2 = qks[j]
            if (q1 & q2) == 0 and (c1 | c2) == full:
                return True, (q1, q2), len(qks)
    return False, None, len(qks)

def test_structure(mode, trials=500):
    rng = random.Random(42)
    no_disj = 0
    no_sp = 0
    for _ in range(trials):
        n = 10
        out = [0] * n
        for v in range(4, n):
            k = rng.randrange(4)
            out[k] |= (1 << v)
            for k2 in range(4):
                if rng.random() < 0.2:
                    out[k2] |= (1 << v)
        if mode == 'matching':
            out[4] |= (1 << 0) | (1 << 1)
            out[5] |= (1 << 2) | (1 << 3)
            out[4] |= (1 << 5)
        elif mode == 'triple':
            out[4] |= (1 << 0) | (1 << 1) | (1 << 2)
            out[5] |= (1 << 3)
            out[4] |= (1 << 5)
        elif mode == 'triangle':
            out[4] |= (1 << 0) | (1 << 1)
            out[5] |= (1 << 1) | (1 << 2)
            out[6] |= (1 << 0) | (1 << 2)
            out[7] |= (1 << 3)
            for u, v in [(4, 5), (5, 6), (6, 4), (4, 7), (5, 7), (6, 7)]:
                out[u] |= (1 << v)
        for u in range(4, n):
            for v in range(4, n):
                if u != v and rng.random() < 0.35:
                    out[u] |= (1 << v)
        qks = all_qks(n, out)
        Kmask = 0b1111
        has_disj = any((q & Kmask) == 0 for q, _ in qks)
        if not has_disj:
            no_disj += 1
            ok, _, _ = has_strong_p(n, out)
            if not ok:
                no_sp += 1
    print(f"mode={mode}: no_disj={no_disj}/{trials}, no_sp={no_sp}")

def check_adv_matching():
    # K={0,1,2,3}, a=4, b=5, x=6, y=7, z=8
    n = 9
    out = [0] * n
    out[0] |= (1<<4) | (1<<7) | (1<<8)
    out[1] |= (1<<4)
    out[2] |= (1<<5) | (1<<6)
    out[3] |= (1<<5)
    out[4] |= (1<<0) | (1<<1) | (1<<5) # a -> k0, k1, b
    out[5] |= (1<<2) | (1<<3) | (1<<8) | (1<<6) # b -> k2, k3, z, x
    out[6] |= (1<<4) # x -> a
    out[7] |= (1<<4) | (1<<5) | (1<<6) # y -> a, b, x
    out[8] |= (1<<4) | (1<<7) # z -> a, y
    qks = all_qks(n, out)
    disj = [q for q, _ in qks if (q & 0b1111) == 0]
    ok, sp, _ = has_strong_p(n, out)
    print(f"adv_matching: |QKs|={len(qks)}, |disj|={len(disj)}, disj={[bin(q) for q in disj]}, SP={ok}")
    if sp:
        print("  SP pair:", bin(sp[0]), bin(sp[1]))
    for q, c1 in qks:
        print("  QK:", [i for i in range(n) if (q>>i)&1])

def check_matching_tourn():
    # K={0,1,2,3}, a=4, b=5, x=6, y1=7, y2=8, y3=9
    n = 10
    out = [0] * n
    out[0] |= (1<<4) | (1<<7) | (1<<8) | (1<<9)
    out[1] |= (1<<4)
    out[2] |= (1<<5) | (1<<6)
    out[3] |= (1<<5)
    out[4] |= (1<<0) | (1<<1) | (1<<5)          # a -> k0, k1, b
    out[5] |= (1<<2) | (1<<3) | (1<<7) | (1<<8) | (1<<9)  # b -> k2, k3, y1, y2, y3
    out[6] |= (1<<4) | (1<<5)                   # x -> a, b
    out[7] |= (1<<8) | (1<<6) | (1<<4)          # y1 -> y2, x, a
    out[8] |= (1<<9) | (1<<6) | (1<<4)          # y2 -> y3, x, a
    out[9] |= (1<<7) | (1<<6) | (1<<4)          # y3 -> y1, x, a
    qks = all_qks(n, out)
    disj = [q for q, _ in qks if (q & 0b1111) == 0]
    ok, sp, _ = has_strong_p(n, out)
    print(f"matching_tourn: |QKs|={len(qks)}, |disj|={len(disj)}, SP={ok}")
    if sp:
        print("  SP pair:", [i for i in range(n) if (sp[0]>>i)&1], [i for i in range(n) if (sp[1]>>i)&1])
    for q, c1 in qks:
        print("  QK:", [i for i in range(n) if (q>>i)&1])

def inspect_graph(name, out):
    n = len(out)
    print(f"\n=== {name} (n={n}) ===")
    for u in range(n):
        nbrs = [v for v in range(n) if (out[u] >> v) & 1]
        print(f"  {u} -> {nbrs}")
    qks = all_qks(n, out)
    ok, sp, _ = has_strong_p(n, out)
    disj = [q for q, _ in qks if (q & 0b1111) == 0]
    print(f"  |QKs|={len(qks)}, |disj_from_K|={len(disj)}, SP={ok}")
    for q, c1 in qks:
        qs = [i for i in range(n) if (q >> i) & 1]
        print(f"    QK: {qs}")

# Lane 200 n=8 witness:
w8 = [16, 32, 64, 128, 41, 202, 28, 8]
inspect_graph("L200_n8", w8)
