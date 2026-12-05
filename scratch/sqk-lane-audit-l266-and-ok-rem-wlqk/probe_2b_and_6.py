from fractions import Fraction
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

def test_thm215_exact_hypotheses():
    rng = random.Random(20261205)
    found_instances = 0
    non_qk_bi = 0
    disjoint_fail = 0
    m0_fail = 0
    uniq_in_fail = 0
    deg0_z_total = 0
    deg0_z_not_king = 0
    deg0_z_not_king_ex = None
    zi_gt1_count = 0
    deg_gt0_z_total = 0
    deg_gt0_no_pair_qk = 0
    deg_gt0_no_pair_qk_ex = None
    zi_no_qk_seed = 0

    for n in [8, 9, 10, 11, 12]:
        for _ in range(4000):
            gbar = [0] * n
            deg = [0] * n
            for b in [1, 2, 3]:
                gbar[0] |= (1 << b)
                gbar[b] |= (1 << 0)
                deg[0] += 1
                deg[b] += 1
            pairs = [(i, j) for i in range(1, n) for j in range(i + 1, n)]
            rng.shuffle(pairs)
            for u, v in pairs:
                if u in (1, 2, 3) and v in (1, 2, 3):
                    continue
                if u == 4 and v in (1, 2, 3):
                    continue
                if deg[u] < 3 and deg[v] < 3 and (gbar[u] & gbar[v]) == 0 and rng.random() < 0.25:
                    gbar[u] |= (1 << v)
                    gbar[v] |= (1 << u)
                    deg[u] += 1
                    deg[v] += 1
            adj = [0] * n
            adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
            if (gbar[0] >> 4) & 1:
                continue
            adj[0] |= (1 << 4)
            for b in [1, 2, 3]:
                adj[4] |= (1 << b)
            for m in range(5, n):
                if not ((gbar[4] >> m) & 1):
                    if rng.random() < 0.85:
                        adj[m] |= (1 << 4)
                    else:
                        adj[4] |= (1 << m)
                if not ((gbar[0] >> m) & 1):
                    if (adj[4] >> m) & 1:
                        adj[0] |= (1 << m)
                    else:
                        if rng.random() < 0.85:
                            adj[m] |= (1 << 0)
                        else:
                            adj[0] |= (1 << m)
            for i in range(1, n):
                for j in range(i + 1, n):
                    if (gbar[i] >> j) & 1:
                        continue
                    if ((adj[i] >> j) & 1) or ((adj[j] >> i) & 1):
                        continue
                    if rng.random() < 0.5:
                        adj[i] |= (1 << j)
                    else:
                        adj[j] |= (1 << i)
            full = (1 << n) - 1
            if (full & ~N2_closed(adj, 1 << 4)) != 1:
                continue
            if not is_sc(adj, n):
                continue
            found_instances += 1
            Zs = []
            for b in [1, 2, 3]:
                Z = full & ~N2_closed(adj, (1 << 0) | (1 << b))
                Zs.append(Z)
                if Z != 0:
                    non_qk_bi += 1
                    if bin(Z).count('1') >= 2:
                        zi_gt1_count += 1
            if (Zs[0] & Zs[1]) or (Zs[0] & Zs[2]) or (Zs[1] & Zs[2]):
                disjoint_fail += 1
            Bmask = (1 << 1) | (1 << 2) | (1 << 3)
            n1_0 = N1_closed(adj, 1 << 0)
            M0 = 0
            for v in range(n):
                if ((n1_0 | Bmask) >> v) & 1:
                    continue
                in_B = sum(1 for b in [1, 2, 3] if (adj[b] >> v) & 1)
                if in_B == 0:
                    M0 |= (1 << v)
            if (M0 & (Zs[0] | Zs[1] | Zs[2])) != 0:
                m0_fail += 1
            preds = [3, 1, 2]
            for idx, b in enumerate([1, 2, 3]):
                Z = Zs[idx]
                if Z == 0:
                    continue
                has_seed_qk = False
                m = Z
                while m:
                    lsb = m & -m
                    z = lsb.bit_length() - 1
                    m ^= lsb
                    in_Bs = [bb for bb in [1, 2, 3] if (adj[bb] >> z) & 1]
                    if in_Bs != [preds[idx]]:
                        uniq_in_fail += 1
                    if gbar[z] == 0:
                        deg0_z_total += 1
                        if N2_closed(adj, 1 << z) != full:
                            deg0_z_not_king += 1
                            if deg0_z_not_king_ex is None:
                                deg0_z_not_king_ex = (n, adj[:], b, z, Z)
                        else:
                            has_seed_qk = True
                    else:
                        deg_gt0_z_total += 1
                        ok = False
                        km = gbar[z]
                        while km:
                            klsb = km & -km
                            k = klsb.bit_length() - 1
                            km ^= klsb
                            if N2_closed(adj, (1 << z) | (1 << k)) == full:
                                ok = True
                                break
                        if not ok:
                            deg_gt0_no_pair_qk += 1
                            if deg_gt0_no_pair_qk_ex is None:
                                deg_gt0_no_pair_qk_ex = (n, adj[:], b, z, Z, gbar[z])
                        else:
                            has_seed_qk = True
                if not has_seed_qk:
                    zi_no_qk_seed += 1

    print(f"found_instances={found_instances}, non_qk_bi={non_qk_bi}, zi_gt1={zi_gt1_count}")
    print(f"disjoint_fail={disjoint_fail}, m0_fail={m0_fail}, uniq_in_fail={uniq_in_fail}")
    print(f"deg0_z_total={deg0_z_total}, deg0_z_not_king={deg0_z_not_king}")
    if deg0_z_not_king_ex:
        n, adj, b, z, Z = deg0_z_not_king_ex
        print(f"  COUNTEREXAMPLE TO UNQUALIFIED DEG-0 SINGLETON KING: n={n}, b={b}, z={z}, Z={bin(Z)}, adj={adj}")
    print(f"deg_gt0_z_total={deg_gt0_z_total}, deg_gt0_no_pair_qk={deg_gt0_no_pair_qk}, zi_no_qk_seed={zi_no_qk_seed}")
    if deg_gt0_no_pair_qk_ex:
        n, adj, b, z, Z, gz = deg_gt0_no_pair_qk_ex
        print(f"  deg_gt0 z with NO pair QK: n={n}, b={b}, z={z}, Z={bin(Z)}, N_bar(z)={bin(gz)}, adj={adj}")

if __name__ == "__main__":
    test_thm215_exact_hypotheses()
