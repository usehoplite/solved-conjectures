import random
from fractions import Fraction

def n1_mask(adj, Q):
    m = Q
    x = Q
    while x:
        b = x & -x
        m |= adj[b.bit_length() - 1]
        x ^= b
    return m

def n2_mask(adj, Q):
    m1 = n1_mask(adj, Q)
    m2 = m1
    x = m1 ^ Q
    while x:
        b = x & -x
        m2 |= adj[b.bit_length() - 1]
        x ^= b
    return m2

def is_indep(adj, Q):
    x = Q
    while x:
        b = x & -x
        if adj[b.bit_length() - 1] & Q:
            return False
        x ^= b
    return True

def test_frac_sp_4state():
    rng = random.Random(2026)
    pairs = [0b0011, 0b0101, 0b0110, 0b1001, 0b1010, 0b1100]
    worst_sqk = Fraction(0, 1)
    worst_ex = None
    for trial in range(1000):
        ns = rng.randint(3, 8)
        v1 = set(range(ns // 2))
        v2 = set(range(ns // 2, ns))
        adj = [0] * ns
        for i in range(ns):
            for j in range(ns):
                if i == j: continue
                if (i in v1 and j in v1) or (i in v2 and j in v2):
                    if i < j and rng.random() < 0.55:
                        adj[i] |= 1 << j
                else:
                    if rng.random() < 0.35:
                        adj[i] |= 1 << j
        cov_states = [0] * 4
        for u in range(ns):
            is_src = not any((adj[w] >> u) & 1 for w in range(ns))
            if is_src or rng.random() < 0.3:
                p = rng.choice(pairs)
                for r in range(4):
                    if (p >> r) & 1:
                        cov_states[r] |= 1 << u
        full = (1 << ns) - 1
        mins = [ns + 1] * 4
        for mask in range(1 << ns):
            if not is_indep(adj, mask):
                continue
            n2 = n2_mask(adj, mask)
            sz = mask.bit_count()
            for r in range(4):
                if (n2 | cov_states[r]) == full and sz < mins[r]:
                    mins[r] = sz
        avg = Fraction(sum(mins), 4)
        ratio = avg / ns
        if ratio > worst_sqk:
            worst_sqk = ratio
            worst_ex = (ns, adj, cov_states, mins)
    print(f"[Frac-SP 4-state Probe] worst avg/|S| = {worst_sqk}, ex = {worst_ex}")

def source_kernel_dag(adj, mask):
    rem = mask
    K = 0
    while rem:
        srcs = 0
        x = rem
        while x:
            b = x & -x
            v = b.bit_length() - 1
            has_in = False
            y = rem
            while y:
                by = y & -y
                if (adj[by.bit_length() - 1] >> v) & 1:
                    has_in = True
                    break
                y ^= by
            if not has_in:
                srcs |= b
            x ^= b
        K |= srcs
        rem &= ~n1_mask(adj, srcs)
    return K

def run_thm3a(adj, n, classes):
    V = list(classes)
    k = len(V)
    changed = True
    while changed:
        changed = False
        for i in range(k - 1):
            x = V[i]
            while x:
                b = x & -x
                v = b.bit_length() - 1
                has_in = False
                y = V[k - 1]
                while y:
                    by = y & -y
                    if (adj[by.bit_length() - 1] >> v) & 1:
                        has_in = True
                        break
                    y ^= by
                if not has_in:
                    V[i] ^= b
                    V[k - 1] |= b
                    changed = True
                x ^= b
    steps = 0
    while True:
        U = 0
        for i in range(k - 1):
            U |= V[i]
        Vk = V[k - 1]
        Kk = source_kernel_dag(adj, Vk)
        X = Vk & ~n1_mask(adj, U)
        P = 0
        x = Kk & X
        while x:
            b = x & -x
            v = b.bit_length() - 1
            has_in = False
            y = X
            while y:
                by = y & -y
                if (adj[by.bit_length() - 1] >> v) & 1:
                    has_in = True
                    break
                y ^= by
            if not has_in:
                P |= b
            x ^= b
        if P == 0:
            W = U | (X & ~Kk)
            return Kk, W, V, steps
        S_list = [0] * (k - 1)
        S_acc = 0
        for i in range(k - 1):
            x = V[i]
            while x:
                b = x & -x
                v = b.bit_length() - 1
                ok = True
                y = Vk | S_acc
                while y:
                    by = y & -y
                    if (adj[by.bit_length() - 1] >> v) & 1:
                        if not (P & by):
                            ok = False
                            break
                    y ^= by
                if ok:
                    S_list[i] |= b
                x ^= b
            S_acc |= S_list[i]
        V[0] = (V[0] & ~S_list[0]) | P
        for i in range(1, k - 1):
            V[i] = V[i] & ~S_list[i]
        V[k - 1] = (Vk & ~P) | S_acc
        steps += 1

def build_9v_obstruction():
    adj = [0] * 9
    for u, v in [(0,1),(1,2),(2,0),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(3,1),(5,2),(7,0)]:
        adj[u] |= 1 << v
    return adj, [1<<0, (1<<1)|(1<<2), 0b111111000]

def test_w_repair():
    adj9, cls9 = build_9v_obstruction()
    Kk, W, _, _ = run_thm3a(adj9, 9, cls9)
    print(f"[9v obs] |K_k|={Kk.bit_count()}, |W|={W.bit_count()}")
    rng = random.Random(777)
    gt_half = 0
    w_repair_ok = 0
    w_repair_fail = 0
    for trial in range(1500):
        n = rng.randint(7, 13)
        c0 = rng.randint(1, n // 3)
        c1 = rng.randint(1, n // 3)
        V0 = (1 << c0) - 1
        V1 = ((1 << c1) - 1) << c0
        V2 = ((1 << n) - 1) ^ V0 ^ V1
        adj = [0] * n
        for i in range(n):
            for j in range(n):
                if i == j: continue
                in_same = ((V0 >> i) & 1 and (V0 >> j) & 1) or ((V1 >> i) & 1 and (V1 >> j) & 1) or ((V2 >> i) & 1 and (V2 >> j) & 1)
                if in_same:
                    if i < j and rng.random() < (0.05 if (V2 >> i) & 1 else 0.4):
                        adj[i] |= 1 << j
                else:
                    if rng.random() < 0.3:
                        adj[i] |= 1 << j
        if any(not any((adj[u] >> v) & 1 for u in range(n)) for v in range(n)):
            continue
        Kk, W, _, _ = run_thm3a(adj, n, [V0, V1, V2])
        if Kk.bit_count() > n // 2:
            gt_half += 1
            full = (1 << n) - 1
            w_verts = [v for v in range(n) if (W >> v) & 1]
            best_sz = n + 1
            def bt_w(idx, cur):
                nonlocal best_sz
                if idx == len(w_verts):
                    if cur == 0: return
                    M = full & ~n2_mask(adj, cur)
                    avail = M
                    x = avail
                    while x:
                        b = x & -x
                        if adj[b.bit_length() - 1] & cur:
                            avail ^= b
                        x ^= b
                    if avail == M and is_indep(adj, M):
                        sz = cur.bit_count() + M.bit_count()
                        if sz < best_sz:
                            best_sz = sz
                    return
                v = w_verts[idx]
                bt_w(idx + 1, cur)
                ok = not (adj[v] & cur)
                if ok:
                    y = cur
                    while y:
                        by = y & -y
                        if (adj[by.bit_length() - 1] >> v) & 1:
                            ok = False; break
                        y ^= by
                if ok:
                    bt_w(idx + 1, cur | (1 << v))
            bt_w(0, 0)
            if best_sz <= n // 2:
                w_repair_ok += 1
            else:
                w_repair_fail += 1
    print(f"[W-Repair Probe] gt_half={gt_half}, ok={w_repair_ok}, fail={w_repair_fail}")

test_frac_sp_4state()
test_w_repair()
