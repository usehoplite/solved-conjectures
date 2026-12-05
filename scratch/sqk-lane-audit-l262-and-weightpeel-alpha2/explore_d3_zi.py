from fractions import Fraction
import random

def is_sc(adj):
    n = len(adj)
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                nxt ^= lb
        if vis != (1 << n) - 1:
            return False
    return True

def complement_adj(adj):
    n = len(adj)
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return [(full ^ (1 << u)) & ~(adj[u] | in_adj[u]) for u in range(n)]

def nplus_closed(adj, mask):
    cov = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        cov |= adj[u]
        m ^= lb
    return cov

def npp_closed(adj, mask):
    return nplus_closed(adj, nplus_closed(adj, mask))

def is_indep(adj, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if adj[u] & mask:
            return False
        m ^= lb
    return True

def is_qk(adj, mask):
    return is_indep(adj, mask) and npp_closed(adj, mask) == (1 << len(adj)) - 1

def weighted_king_pair(adj, w, x):
    n = len(adj)
    comp = complement_adj(adj)
    nx = comp[x]
    if nx == 0:
        return 1 << x
    best_k = -1
    best_key = None
    m = nx
    while m:
        lb = m & -m
        k = lb.bit_length() - 1
        cov_sub = (1 << k) | (adj[k] & nx)
        w_cov = sum(w[v] for v in range(n) if (cov_sub >> v) & 1)
        d_sub = bin(adj[k] & nx).count("1")
        key = (w_cov, d_sub)
        if best_key is None or key > best_key:
            best_key = key
            best_k = k
        m ^= lb
    return (1 << x) | (1 << best_k)

def repair_qw(adj, w, x):
    n = len(adj)
    full = (1 << n) - 1
    q = weighted_king_pair(adj, w, x)
    if is_qk(adj, q):
        return q, 0
    visited = {x}
    for step in range(1, n + 1):
        zx = full ^ npp_closed(adj, q)
        best_z = -1
        best_key = None
        m = zx
        while m:
            lb = m & -m
            z = lb.bit_length() - 1
            cov_z = (1 << z) | adj[z]
            wz = sum(w[v] for v in range(n) if (cov_z >> v) & 1)
            dz = bin(adj[z] & zx).count("1")
            key = (wz, dz)
            if best_key is None or key > best_key:
                best_key = key
                best_z = z
            m ^= lb
        if is_qk(adj, 1 << best_z):
            return 1 << best_z, step
        q = weighted_king_pair(adj, w, best_z)
        if is_qk(adj, q):
            return q, step
        if best_z in visited:
            return None, -1
        visited.add(best_z)
    return None, -1

def gen_adversarial_d3(n, rng):
    for _ in range(2000):
        comp = [0] * n
        deg = [0] * n
        for b in [1, 2, 3]:
            comp[0] |= (1 << b)
            comp[b] |= 1
            deg[0] += 1
            deg[b] += 1
        extra_pairs = [(u, v) for u in range(1, n) for v in range(u + 1, n)
                       if not (u in (1,2,3) and v in (1,2,3))
                       and not (u in (1,2,3) and v == 4)]
        rng.shuffle(extra_pairs)
        p = rng.uniform(0.0, 0.7)
        for u, v in extra_pairs:
            if rng.random() > p:
                continue
            if deg[u] >= 3 or deg[v] >= 3:
                continue
            if comp[u] & comp[v]:
                continue
            comp[u] |= (1 << v)
            comp[v] |= (1 << u)
            deg[u] += 1
            deg[v] += 1
        adj = [0] * n
        adj[1] |= (1 << 2)
        adj[2] |= (1 << 3)
        adj[3] |= (1 << 1)
        adj[0] |= (1 << 4)
        adj[4] |= (1 << 1) | (1 << 2) | (1 << 3)
        for m in range(5, n):
            adj[m] |= 1
            if not ((comp[m] >> 4) & 1):
                adj[m] |= (1 << 4)
        for u in range(1, n):
            for v in range(u + 1, n):
                if (comp[u] >> v) & 1:
                    continue
                if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                    continue
                if rng.random() < 0.5:
                    adj[u] |= (1 << v)
                else:
                    adj[v] |= (1 << u)
        if is_sc(adj):
            return adj
    return None

def main():
    rng = random.Random(999)
    zi_checked = 0
    zi_disjoint_ok = 0
    zi_unique_b_ok = 0
    repair_cycles = 0
    repair_lt_half = 0
    repair_max_steps = 0
    min_rep_avg = Fraction(1)
    total_rep_runs = 0

    for n in [8, 9, 10, 11]:
        for _ in range(100):
            adj = gen_adversarial_d3(n, rng)
            if adj is None:
                continue
            full = (1 << n) - 1
            # Check Disjoint-Z_i property for S={4}, u*=0, B={1,2,3}
            u_mask = full ^ npp_closed(adj, 1 << 4)
            if u_mask == 1:  # U = {0}
                zi_checked += 1
                z = []
                for b in [1, 2, 3]:
                    p = 1 | (1 << b)
                    z.append(full ^ npp_closed(adj, p))
                if (z[0] & z[1]) == 0 and (z[1] & z[2]) == 0 and (z[0] & z[2]) == 0:
                    zi_disjoint_ok += 1
                ok_b = True
                # b1=1, b2=2, b3=3 with 1->2->3->1; b_{i-1} for i=0,1,2 is 3,1,2
                prev_b = [3, 1, 2]
                for i in range(3):
                    m = z[i]
                    while m:
                        lb = m & -m
                        v = lb.bit_length() - 1
                        if not ((adj[prev_b[i]] >> v) & 1):
                            ok_b = False
                        for other_b in [1, 2, 3]:
                            if other_b != prev_b[i] and ((adj[other_b] >> v) & 1):
                                ok_b = False
                        m ^= lb
                if ok_b:
                    zi_unique_b_ok += 1

            # Test repair_qw with 2 random weights
            for _ in range(2):
                w_raw = [Fraction(rng.choice([0, 1, 1, 2, 3, 5])) for _ in range(n)]
                s = sum(w_raw)
                if s == 0:
                    continue
                w = [x / s for x in w_raw]
                total_rep_runs += 1
                avg = Fraction(0)
                ok = True
                for x in range(n):
                    qr, st = repair_qw(adj, w, x)
                    if qr is None:
                        repair_cycles += 1
                        ok = False
                        break
                    if st > repair_max_steps:
                        repair_max_steps = st
                    cov = sum(w[v] for v in range(n) if (nplus_closed(adj, qr) >> v) & 1)
                    avg += w[x] * cov
                if ok:
                    if avg < min_rep_avg:
                        min_rep_avg = avg
                    if avg < Fraction(1, 2):
                        repair_lt_half += 1

    print(f"Disjoint-Z_i lemma check: {zi_checked} instances, disjoint={zi_disjoint_ok}/{zi_checked}, unique_b_prev={zi_unique_b_ok}/{zi_checked}")
    print(f"repair_qw on {total_rep_runs} adversarial Delta<=3 instances:")
    print(f"  cycles={repair_cycles}, avg<1/2={repair_lt_half}, max_steps={repair_max_steps}, min_avg={min_rep_avg} ({float(min_rep_avg):.5f})")

main()
