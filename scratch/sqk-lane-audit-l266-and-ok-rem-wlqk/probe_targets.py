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

def has_100_qk(adj, n, T):
    full = (1 << n) - 1
    def bt(v, cur, forbid):
        if v == n:
            return cur != 0 and N2_closed(adj, cur) == full and (N1_closed(adj, cur) & T) == T
        if bt(v + 1, cur, forbid):
            return True
        if not ((forbid >> v) & 1):
            nb = adj[v]
            for u in range(n):
                if (adj[u] >> v) & 1:
                    nb |= (1 << u)
            if bt(v + 1, cur | (1 << v), forbid | nb | (1 << v)):
                return True
        return False
    return bt(0, 0, 0)

def test_adversarial_digon():
    rng = random.Random(2026)
    fails = 0
    for trial in range(50000):
        n = 5 if trial < 25000 else 6
        adj = [0] * n
        adj[0] = 1 << 1
        adj[1] = 1 << 0
        adj[2] |= (1 << 3)
        adj[3] |= (1 << 4)
        adj[4] |= (1 << 2)
        for i in range(n):
            for j in range(n):
                if i == j or (i < 2 and j < 2) or (2 <= i <= 4 and 2 <= j <= 4):
                    continue
                if rng.random() < 0.35:
                    adj[i] |= (1 << j)
        if not has_100_qk(adj, n, 3):
            fails += 1
            print(f"FOUND DIGON COUNTEREXAMPLE! n={n}, adj={adj}")
            break
    print(f"Adversarial digon + C3 test (50,000 trials): fails={fails}")

def test_adversarial_C4():
    rng = random.Random(2027)
    fails = 0
    for trial in range(30000):
        n = 6 if trial < 15000 else 7
        adj = [0] * n
        adj[0] = 1 << 1
        adj[1] = 1 << 2
        adj[2] = 1 << 3
        adj[3] = 1 << 0
        for i in range(n):
            for j in range(max(4, i + 1), n):
                r = rng.random()
                if r < 0.4:
                    adj[i] |= (1 << j)
                elif r < 0.8:
                    adj[j] |= (1 << i)
        if not has_100_qk(adj, n, 15):
            fails += 1
            print(f"FOUND C4 COUNTEREXAMPLE! n={n}, adj={adj}")
            break
    print(f"Adversarial C4 oriented test (30,000 trials): fails={fails}")

def test_adversarial_C4_digons_outside():
    rng = random.Random(2028)
    fails = 0
    for trial in range(20000):
        n = 6
        adj = [0] * n
        adj[0] = 1 << 1
        adj[1] = 1 << 2
        adj[2] = 1 << 3
        adj[3] = 1 << 0
        for i in range(n):
            for j in range(n):
                if i == j or (i < 4 and j < 4):
                    continue
                if rng.random() < 0.35:
                    adj[i] |= (1 << j)
        if not has_100_qk(adj, n, 15):
            fails += 1
            print(f"FOUND C4 (with digons outside) COUNTEREXAMPLE! n={n}, adj={adj}")
            break
    print(f"Adversarial C4 + digons outside (20,000 trials): fails={fails}")

def test_delta3_Z_replacement():
    rng = random.Random(31415)
    total_sc = 0
    non_qk_events = 0
    z_deg_gt0_events = 0
    z_qw_fails = 0
    z_any_qk_fails = 0

    def is_sc(adj, n):
        full = (1 << n) - 1
        for s in range(n):
            vis = 1 << s
            q = [s]
            while q:
                u = q.pop()
                m = adj[u] & ~vis
                while m:
                    lsb = m & -m
                    vis |= lsb
                    q.append(lsb.bit_length() - 1)
                    m ^= lsb
            if vis != full:
                return False
        return True

    for n in range(7, 13):
        for _ in range(3000):
            gbar = [0] * n
            deg = [0] * n
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            rng.shuffle(pairs)
            for leaf in [1, 2, 3]:
                gbar[0] |= (1 << leaf)
                gbar[leaf] |= (1 << 0)
                deg[0] += 1
                deg[leaf] += 1
            for u, v in pairs:
                if (gbar[u] >> v) & 1:
                    continue
                if deg[u] < 3 and deg[v] < 3 and (gbar[u] & gbar[v]) == 0 and rng.random() < 0.4:
                    gbar[u] |= (1 << v)
                    gbar[v] |= (1 << u)
                    deg[u] += 1
                    deg[v] += 1
            adj = [0] * n
            adj[1] |= (1 << 2)
            adj[2] |= (1 << 3)
            adj[3] |= (1 << 1)
            for i in range(n):
                for j in range(i + 1, n):
                    if (gbar[i] >> j) & 1:
                        continue
                    if (i, j) in [(1,2), (2,3), (1,3)]:
                        continue
                    if rng.random() < 0.5:
                        adj[i] |= (1 << j)
                    else:
                        adj[j] |= (1 << i)
            if not is_sc(adj, n):
                continue
            total_sc += 1
            full = (1 << n) - 1
            for b in [1, 2, 3]:
                Q = (1 << 0) | (1 << b)
                Z = full & ~N2_closed(adj, Q)
                if Z != 0:
                    non_qk_events += 1
                    m = Z
                    has_qk_in_Z = False
                    while m:
                        lsb = m & -m
                        z = lsb.bit_length() - 1
                        m ^= lsb
                        nz = gbar[z]
                        if nz != 0:
                            z_deg_gt0_events += 1
                            ok_z = False
                            km = nz
                            while km:
                                klsb = km & -km
                                k = klsb.bit_length() - 1
                                km ^= klsb
                                if N2_closed(adj, (1 << z) | (1 << k)) == full:
                                    ok_z = True
                                    break
                            if not ok_z:
                                z_qw_fails += 1
                        else:
                            assert N2_closed(adj, 1 << z) == full, "Thm 2.15 violation!"
                            ok_z = True
                        if ok_z:
                            has_qk_in_Z = True
                    if not has_qk_in_Z:
                        z_any_qk_fails += 1
    print(f"Delta<=3 Z_i check: total_sc={total_sc}, non_qk_events={non_qk_events}, z_deg_gt0={z_deg_gt0_events}, z_no_pair_qk={z_qw_fails}, Z_no_qk_at_all={z_any_qk_fails}")

if __name__ == "__main__":
    test_adversarial_digon()
    test_adversarial_C4()
    test_adversarial_C4_digons_outside()
    test_delta3_Z_replacement()
