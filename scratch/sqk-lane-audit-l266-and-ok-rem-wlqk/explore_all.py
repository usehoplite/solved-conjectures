from fractions import Fraction
import itertools
import random

def N1_closed(adj, S):
    res = S
    m = S
    while m:
        lsb = m & -m
        res |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return res

def N2_closed(adj, S):
    return N1_closed(adj, N1_closed(adj, S))

def all_qks(adj, n):
    full = (1 << n) - 1
    qks = []
    def bt(v, cur, forbid):
        if v == n:
            if cur and N2_closed(adj, cur) == full:
                qks.append(cur)
            return
        bt(v + 1, cur, forbid)
        if not ((forbid >> v) & 1):
            nb = adj[v]
            for u in range(n):
                if (adj[u] >> v) & 1:
                    nb |= (1 << u)
            bt(v + 1, cur | (1 << v), forbid | nb | (1 << v))
    bt(0, 0, 0)
    return qks

def has_out_kernel(adj, subset):
    verts = [i for i in range(len(adj)) if (subset >> i) & 1]
    def bt(idx, cur, forbid):
        if idx == len(verts):
            return (N1_closed(adj, cur) & subset) == subset
        if bt(idx + 1, cur, forbid):
            return True
        v = verts[idx]
        if not ((forbid >> v) & 1):
            nb = adj[v]
            for u in verts:
                if (adj[u] >> v) & 1:
                    nb |= (1 << u)
            if bt(idx + 1, cur | (1 << v), forbid | nb | (1 << v)):
                return True
        return False
    return bt(0, 0, 0)

def test_out_kernel_perfect_C4():
    print("=== Test 1: Out-kernel 100%-coverage counterexamples ===")
    # 1a. Verify 5-vertex counterexample: T={0,1,2,3} with 0->1,2,3 and 1->2->3->1, source 4->0
    adj5 = [0b01110, 0b00100, 0b01000, 0b00010, 0b00001]
    T = 0b01111
    qks = all_qks(adj5, 5)
    cov100 = [q for q in qks if (N1_closed(adj5, q) & T) == T]
    print(f"5-vertex (0->C3 + source 4->0): has_out_kernel(T)={has_out_kernel(adj5, T)}, #QKs={len(qks)}, #100%-covering QKs={len(cov100)}")

    # 1b. Strongly connected counterexample with T having a singleton out-kernel?
    rng = random.Random(1)
    sc_ce = None
    for n in [5, 6, 7]:
        for _ in range(5000):
            adj = [0] * n
            adj[0] = 0b01110
            adj[1] = 0b00100
            adj[2] = 0b01000
            adj[3] = 0b00010
            for i in range(n):
                for j in range(max(4, i+1), n):
                    r = rng.random()
                    if r < 0.35:
                        adj[i] |= (1 << j)
                    elif r < 0.70:
                        adj[j] |= (1 << i)
            def is_sc(a, nn):
                full = (1 << nn) - 1
                for s in range(nn):
                    vis = 1 << s
                    q = [s]
                    while q:
                        u = q.pop()
                        m = a[u] & ~vis
                        while m:
                            lsb = m & -m
                            vis |= lsb
                            q.append(lsb.bit_length() - 1)
                            m ^= lsb
                    if vis != full:
                        return False
                return True
            if not is_sc(adj, n):
                continue
            qks = all_qks(adj, n)
            if not any((N1_closed(adj, q) & T) == T for q in qks):
                sc_ce = (n, adj)
                break
        if sc_ce:
            break
    print(f"Strongly connected counterexample for T=(0->C3): {sc_ce}")

    # 1c. Test out-kernel-PERFECT T = C4 (0->1->2->3->0) inside arbitrary oriented digraphs n=5,6,7,8
    print("Testing out-kernel-perfect T = C4 (0->1->2->3->0) inside random oriented digraphs n=5..8...")
    c4_ce = None
    for n in [5, 6, 7, 8]:
        for trial in range(4000):
            adj = [0] * n
            adj[0] = 1 << 1
            adj[1] = 1 << 2
            adj[2] = 1 << 3
            adj[3] = 1 << 0
            for i in range(n):
                for j in range(max(4, i+1), n):
                    r = rng.random()
                    if r < 0.35:
                        adj[i] |= (1 << j)
                    elif r < 0.70:
                        adj[j] |= (1 << i)
            qks = all_qks(adj, n)
            if not any((N1_closed(adj, q) & T) == T for q in qks):
                c4_ce = (n, adj)
                break
        if c4_ce:
            break
    print(f"Counterexample for out-kernel-perfect T=C4: {c4_ce}")

    # 1d. Also test T = C4 with digons allowed outside T
    c4_digon_ce = None
    for n in [5, 6, 7]:
        for trial in range(3000):
            adj = [0] * n
            adj[0] = 1 << 1
            adj[1] = 1 << 2
            adj[2] = 1 << 3
            adj[3] = 1 << 0
            for i in range(n):
                for j in range(max(4, i+1), n):
                    if rng.random() < 0.45:
                        adj[i] |= (1 << j)
                    if rng.random() < 0.45:
                        adj[j] |= (1 << i)
            qks = all_qks(adj, n)
            if not any((N1_closed(adj, q) & T) == T for q in qks):
                c4_digon_ce = (n, adj)
                break
        if c4_digon_ce:
            break
    print(f"Counterexample for T=C4 with digons outside T: {c4_digon_ce}")

    # 1e. Also test T = single digon (0 <-> 1), which is out-kernel-perfect!
    digon_ce = None
    T2 = 0b11
    for n in [3, 4, 5, 6]:
        for trial in range(3000):
            adj = [0] * n
            adj[0] = 1 << 1
            adj[1] = 1 << 0
            for i in range(n):
                for j in range(max(2, i+1), n):
                    if rng.random() < 0.45:
                        adj[i] |= (1 << j)
                    if rng.random() < 0.45:
                        adj[j] |= (1 << i)
            qks = all_qks(adj, n)
            if not any((N1_closed(adj, q) & T2) == T2 for q in qks):
                digon_ce = (n, adj)
                break
        if digon_ce:
            break
    print(f"Counterexample for T=(0<->1) with digons outside T: {digon_ce}")

def test_T6_star_embedding():
    print("\n=== Test 2: T_6* under w=(1/5,1/5,1/5,2/15,2/15,2/15) ===")
    w = [Fraction(1,5), Fraction(1,5), Fraction(1,5), Fraction(2,15), Fraction(2,15), Fraction(2,15)]
    rng = random.Random(7)
    found = []
    pairs = [(i, j) for i in range(6) for j in range(i+1, 6)]
    for mask in range(1 << 15):
        adj = [0] * 6
        for idx, (i, j) in enumerate(pairs):
            if (mask >> idx) & 1:
                adj[i] |= (1 << j)
            else:
                adj[j] |= (1 << i)
        ok = True
        for x in range(6):
            wn = sum(w[u] for u in range(6) if (adj[x] >> u) & 1)
            if wn <= w[x]:
                ok = False
                break
            rx = ((1 << 6) - 1) & ~(adj[x] | (1 << x))
            rem = rx
            acyc = True
            while rem:
                f = 0
                m = rem
                while m:
                    lsb = m & -m
                    if (adj[lsb.bit_length()-1] & rem) == 0:
                        f = lsb
                        break
                    m ^= lsb
                if not f:
                    acyc = False
                    break
                rem ^= f
            if acyc and wn <= Fraction(1, 2):
                ok = False
                break
        if ok:
            found.append(adj)
            if len(found) == 1:
                print(f"Found T_6*: adj={adj}")
                for x in range(6):
                    outs = [u for u in range(6) if (adj[x] >> u) & 1]
                    wn = sum(w[u] for u in outs)
                    print(f"  v={x} (w={w[x]}): out={outs}, w(N^+)={wn}")
                qks = all_qks(adj, 6)
                best = max(sum(w[u] for u in range(6) if (N1_closed(adj, q) >> u) & 1) for q in qks)
                print(f"  In T_6* itself: #QKs={len(qks)}, max QK cov = {best}")
    print(f"Total 6-vertex tournaments surviving Thm 2.12+2.13 under w=(1/5^3, 2/15^3): {len(found)}")

    if found:
        T6 = found[0]
        min_cov = Fraction(1, 1)
        worst = None
        for n in [7, 8]:
            for _ in range(3000):
                adj = T6 + [0] * (n - 6)
                for i in range(n):
                    for j in range(max(6, i+1), n):
                        r = rng.random()
                        if r < 0.35:
                            adj[i] |= (1 << j)
                        elif r < 0.70:
                            adj[j] |= (1 << i)
                qks = all_qks(adj, n)
                best = max(sum(w[u] for u in range(6) if (N1_closed(adj, q) >> u) & 1) for q in qks)
                if best < min_cov:
                    min_cov = best
                    worst = (n, adj)
        print(f"Embedding T_6* in random oriented digraphs (n=7,8): min max-QK cov = {min_cov}")

if __name__ == "__main__":
    test_out_kernel_perfect_C4()
    test_T6_star_embedding()
