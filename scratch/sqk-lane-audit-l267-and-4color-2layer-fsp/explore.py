import random
from fractions import Fraction

def all_qks(n, adj):
    qks = []
    full = (1 << n) - 1
    in_adj = [0] * n
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    def bt(idx, mask, forb):
        if idx == n:
            if mask == 0:
                return
            c1 = mask
            m = mask
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                c1 |= adj[u]
                m ^= lb
            c2 = c1
            m = c1
            while m:
                lb = m & -m
                u = lb.bit_length() - 1
                c2 |= adj[u]
                m ^= lb
            if c2 == full:
                qks.append((mask, c1))
            return
        bt(idx + 1, mask, forb)
        if not ((forb >> idx) & 1):
            bt(idx + 1, mask | (1 << idx), forb | adj[idx] | in_adj[idx])
    bt(0, 0, 0)
    return qks

def has_strong_p(n, adj):
    qks = all_qks(n, adj)
    full = (1 << n) - 1
    for i in range(len(qks)):
        m1, c1 = qks[i]
        s1 = m1.bit_count()
        for j in range(i, len(qks)):
            m2, c2 = qks[j]
            if (c1 | c2) == full and s1 + m2.bit_count() <= n:
                return True, (m1, m2)
    return False, None

def chi_undir(n, adj):
    undir = [0] * n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    def can(k):
        col = [-1] * n
        def bt(u):
            if u == n:
                return True
            used = 0
            for v in range(u):
                if (undir[u] >> v) & 1:
                    used |= (1 << col[v])
            for c in range(k):
                if not ((used >> c) & 1):
                    col[u] = c
                    if bt(u + 1):
                        return True
            return False
        return bt(0)
    for k in range(1, n + 1):
        if can(k):
            return k
    return n

def main():
    rng = random.Random(42)
    fails = 0
    for trial in range(200):
        n = rng.randint(6, 12)
        colors = [rng.randint(0, 3) for _ in range(n)]
        for c in range(4):
            colors[c] = c
        adj = [0] * n
        p_arc = rng.uniform(0.25, 0.85)
        oriented = (trial % 2 == 0)
        for u in range(n):
            for v in range(u + 1, n):
                if colors[u] == colors[v]:
                    continue
                if oriented:
                    if rng.random() < p_arc:
                        if rng.random() < 0.5:
                            adj[u] |= (1 << v)
                        else:
                            adj[v] |= (1 << u)
                else:
                    if rng.random() < p_arc:
                        adj[u] |= (1 << v)
                    if rng.random() < p_arc:
                        adj[v] |= (1 << u)
        for v in range(n):
            if not any((adj[u] >> v) & 1 for u in range(n)):
                cands = [u for u in range(n) if colors[u] != colors[v]]
                u = rng.choice(cands)
                adj[u] |= (1 << v)
        ok, _ = has_strong_p(n, adj)
        if not ok:
            fails += 1
            print("FAIL 4-colorable:", n, colors, adj)
            break
    print(f"4-colorable random test: fails = {fails} / 200")

    adj9 = [14, 168, 98, 292, 1, 449, 283, 93, 135]
    ok9, _ = has_strong_p(9, adj9)
    qks9 = all_qks(9, adj9)
    print(f"9v_2A_CE: strong_p={ok9}, #qks={len(qks9)}, chi={chi_undir(9, adj9)}")

if __name__ == "__main__":
    main()
