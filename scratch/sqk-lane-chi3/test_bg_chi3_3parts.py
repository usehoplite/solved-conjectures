#!/usr/bin/env python3
"""
Test if a chi_vec(T) = 3 tournament built around Paley_7 (with outer vertices split across all 3 transitive parts A0, A1, A2)
can have Banks(T) disjoint from Paley_7 while every outer vertex beats <= 3 vertices of Paley_7.
"""
import random

def paley7():
    n = 7
    qr = {1, 2, 4}
    adj = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and ((v - u) % n) in qr:
                adj[u] |= (1 << v)
    return n, adj

def is_acyclic(mask, adj):
    rem = mask
    while rem:
        src = 0
        m = rem
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if (adj[u] & rem) == (rem ^ (1 << u)):
                src = 1 << u
                break
        if not src:
            return False
        rem ^= src
    return True

def main():
    n0, adj0 = paley7()
    # A0 = [0,1,2], A1 = [3,4,5], A2 = [6]
    A = [[0, 1, 2], [3, 4, 5], [6]]
    # Find all masks S of size 3 (out-neighborhood in Paley_7) that are compatible with A0, A1, A2:
    # Wait: for u to be in A0=[0,1,2], S & {0,1,2} must be a suffix: {}, {2}, {1,2}, {0,1,2}.
    # Even better: we can take ALL 35 triples of Paley_7 (or the 21 transitive triples) and assign each to a compatible part!
    # Wait: every vertex u in O_c must have a position in A_c (before 0, between 0 and 1, between 1 and 2, after 2).
    # If u is placed at position pos in A_c, its arcs to A_c are fixed, and its arcs to OTHER parts of Paley_7 are free (just total size <= 3)!
    # And between two outer vertices u in O_c1, v in O_c2:
    #   - if c1 == c2: fixed by their positions in A_{c1} (and tie-break order within same position)
    #   - if c1 != c2: FREE!
    # Let's take the 21 transitive triples of Paley_7, assign each to a compatible part (preferring A0, A1 over A2 to balance),
    # and orient cross-arcs between O_0, O_1, O_2 randomly or cyclically!
    mts = []
    for a in range(7):
        for b in range(7):
            if not ((adj0[a] >> b) & 1): continue
            for c in range(7):
                if ((adj0[a] >> c) & 1) and ((adj0[b] >> c) & 1):
                    mts.append((1 << a) | (1 << b) | (1 << c))
    mts = sorted(set(mts))
    assert len(mts) == 21

    def compat_pos(S, part):
        # returns position p in 0..len(part) such that S & part == suffix from p, else -1
        pm = sum(1 << x for x in part)
        sp = S & pm
        cur = 0
        for p in range(len(part), -1, -1):
            if sp == cur:
                return p
            if p > 0:
                cur |= (1 << part[p - 1])
        return -1

    # Assign each triple to a part
    O_parts = [[], [], []] # (pos, S)
    for S in mts:
        opts = []
        for c in range(3):
            p = compat_pos(S, A[c])
            if p != -1:
                opts.append((len(O_parts[c]), c, p))
        opts.sort()
        _, c, p = opts[0]
        O_parts[c].append((p, S))
    for c in range(3):
        O_parts[c].sort()
    print("Balanced assignment of 21 triples to parts:", [len(x) for x in O_parts])

    # Test 50 random cross-orientations of O_0, O_1, O_2 (and also cyclic O_0 -> O_1 -> O_2 -> O_0)
    rng = random.Random(123)
    N = 7 + 21
    verts_O = []
    for c in range(3):
        for pos, S in O_parts[c]:
            verts_O.append((c, pos, S))

    def test_orientation(mode):
        adj = [0] * N
        for u in range(7): adj[u] = adj0[u]
        for i, (c, pos, S) in enumerate(verts_O):
            u = 7 + i
            for v in range(7):
                if (S >> v) & 1: adj[u] |= (1 << v)
                else: adj[v] |= (1 << u)
        for i in range(21):
            ci, posi, _ = verts_O[i]
            for j in range(i + 1, 21):
                cj, posj, _ = verts_O[j]
                if ci == cj:
                    # i comes before j in sorted order, so i -> j
                    adj[7 + i] |= (1 << (7 + j))
                else:
                    if mode == "cyclic":
                        if (cj - ci) % 3 == 1:
                            adj[7 + i] |= (1 << (7 + j))
                        else:
                            adj[7 + j] |= (1 << (7 + i))
                    else:
                        if rng.random() < 0.5:
                            adj[7 + i] |= (1 << (7 + j))
                        else:
                            adj[7 + j] |= (1 << (7 + i))
        # Verify chi_vec <= 3!
        for c in range(3):
            mask = sum(1 << x for x in A[c])
            for i, (ci, _, _) in enumerate(verts_O):
                if ci == c: mask |= (1 << (7 + i))
            assert is_acyclic(mask, adj), f"Part {c} not acyclic!"

        full = (1 << N) - 1
        def is_banks(v):
            out_v = adj[v]
            in_v = full ^ out_v ^ (1 << v)
            def dfs(cand, uncov):
                if uncov == 0: return True
                if cand == 0: return False
                reach = 0
                m = cand
                while m:
                    lsb = m & -m
                    reach |= adj[lsb.bit_length() - 1]
                    m ^= lsb
                if (uncov & ~reach) != 0: return False
                m = cand
                while m:
                    lsb = m & -m
                    x = lsb.bit_length() - 1
                    m ^= lsb
                    if dfs(cand & adj[x], uncov & ~adj[x]): return True
                return False
            return dfs(out_v, in_v)

        p7_b = [v for v in range(7) if is_banks(v)]
        return p7_b

    print("Cyclic O0->O1->O2->O0: Paley_7 in Banks =", test_orientation("cyclic"))
    min_cnt = 7
    for t in range(30):
        b = test_orientation("rand")
        if len(b) < min_cnt:
            min_cnt = len(b)
            print(f"  Trial {t}: Paley_7 in Banks ({len(b)}) = {b}")

if __name__ == "__main__":
    main()
