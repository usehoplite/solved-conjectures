#!/usr/bin/env python3
"""
1) Verify the exact 25-vertex oriented source-free digraph D2(k=4, m=7) (and general D2(k, m))
   proving the exact one-sided O(1)-gadget barrier for Case B-(0, 2).
2) Exhaustively verify ALL strictly oriented source-free digraphs on n=4 and n=5:
   confirm 0 instances of all_dist2_hit_N+ (proving n2 >= 6 unconditionally in Case B!).
"""

def build_D2_km(k, m):
    # Vertices:
    # 0: v0 (0 -> 1)
    # 1: c (1 -> 2)
    # 2: v2 (2 -> 0, 2 -> a_0..a_{m-1}, 2 -> x1, x2, x3)
    # 3, 4, 5: x1, x2, x3 (3-cycle 3->4->5->3; each -> 1)
    # 6 .. 6+m-1: a_0..a_{m-1} (sinks from 2)
    # 6+m .. 6+m+3k-1: S1 (k sinks from x1), S2 (k sinks from x2), S3 (k sinks from x3)
    n = 6 + m + 3 * k
    out = [set() for _ in range(n)]
    out[0].add(1)
    out[1].add(2)
    out[2].add(0)
    for x in [3, 4, 5]:
        out[2].add(x)
        out[x].add(1)
    out[3].add(4); out[4].add(5); out[5].add(3)
    for i in range(m):
        out[2].add(6 + i)
    for j in range(3):
        x = 3 + j
        for i in range(k):
            out[x].add(6 + m + j * k + i)
    return n, out, 1

def check_D2_km(k, m):
    n, out, c = build_D2_km(k, m)
    # Verify strictly oriented and source-free
    inn = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            assert u != v and u not in out[v], "Not strictly oriented!"
            inn[v].add(u)
    assert all(len(inn[v]) >= 1 for v in range(n)), "Not source-free!"
    assert len(inn[c]) == 4

    # Compute minimum QK sizes in each regime by exact structural enumeration over the 6 core vertices {0,1,2,3,4,5}!
    # For any independent subset C_core of {0..5}, every sink v in {6..n-1} has a unique in-neighbor p(v) in {2,3,4,5}.
    # A sink v is 2-reached by C_core iff p(v) is 0- or 1-reached by C_core; otherwise v MUST be included in Q!
    core = [0, 1, 2, 3, 4, 5]
    # All independent subsets of core
    min_dist0 = 999
    min_dist1 = 999
    min_dist2_avoid = 999
    min_dist2_hit = 999
    min_L2 = 999 # independent of c (so no 0,1,2,3,4,5!), 2-reaching V \ reach2(c)

    # reach2(c) = {1, 2, 0, 3, 4, 5, a_0..a_{m-1}} -> V \ reach2(c) = S1 U S2 U S3 (size 3k)!
    # Since N[c] = {0, 1, 2, 3, 4, 5}, V \ N[c] consists ONLY of sinks, so any L2 set MUST contain all of S1 U S2 U S3 (size 3k)!
    reach2_c = {c} | out[c]
    for y in out[c]: reach2_c |= out[y]
    N_closed_c = {c} | out[c] | inn[c]
    assert N_closed_c == {0, 1, 2, 3, 4, 5}
    assert set(range(n)) - reach2_c == set(range(6 + m, n))
    min_L2 = 3 * k

    for mask in range(1 << 6):
        S = {v for v in range(6) if (mask >> v) & 1}
        # Check independence
        if any(v in out[u] for u in S for v in S):
            continue
        # Compute 2-reach of S inside core and on sinks
        r1 = set(S)
        for u in S: r1 |= out[u]
        r2 = set(r1)
        for u in r1: r2 |= out[u]
        # Every core vertex must be in r2 (sinks have no out-arcs so sinks cannot help reach core!)
        if not set(range(6)).issubset(r2):
            continue
        # Sinks not in r2 must be added to Q (sinks are independent of S iff their unique in-neighbor is not in S,
        # which is automatic since if their in-neighbor were in S they'd be in r1 <= r2!)
        forced_sinks = set(range(6, n)) - r2
        Q = S | forced_sinks
        sz = len(Q)
        if c in Q:
            min_dist0 = min(min_dist0, sz)
        elif Q & inn[c]:
            min_dist1 = min(min_dist1, sz)
        else:
            if Q & out[c]:
                min_dist2_hit = min(min_dist2_hit, sz)
            else:
                min_dist2_avoid = min(min_dist2_avoid, sz)

    half = n // 2
    print(f"D2(k={k}, m={m}): n={n}, floor(n/2)={half} | min_dist0={min_dist0}, min_dist1={min_dist1}, "
          f"min_dist2_hit={min_dist2_hit}, min_dist2_avoid={min_dist2_avoid}, min_L2={min_L2}")
    assert min_dist0 == 1 + 3 * k
    assert min_dist1 == 2 + m + k
    assert min_dist2_hit == 1
    assert min_dist2_avoid == 999
    assert min_L2 == 3 * k

check_D2_km(4, 7)
check_D2_km(10, 18)
check_D2_km(20, 38)

# Exhaustive check of ALL strictly oriented source-free digraphs on n=4 and n=5!
def exhaustive_check(n):
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    m_pairs = len(pairs)
    # 3 choices per pair: 0 (none), 1 (u->v), 2 (v->u).
    # For n=4: 3^6 = 729; for n=5: 3^10 = 59,049 — super fast in Python!
    sf_cnt = 0
    all2_cnt = 0
    all2_hit_cnt = 0
    all_mask = (1 << n) - 1
    max_sz = n // 2
    adj = [0] * n

    def rec(idx):
        nonlocal sf_cnt, all2_cnt, all2_hit_cnt
        if idx == m_pairs:
            # Check source-free
            inn = 0
            for u in range(n): inn |= adj[u]
            if inn != all_mask:
                return
            sf_cnt += 1
            # Compute undir and reach2
            undir = [0] * n
            reach2 = [0] * n
            for u in range(n):
                r = (1 << u) | adj[u]
                o = adj[u]
                while o:
                    lb = o & -o
                    v = lb.bit_length() - 1
                    r |= adj[v]
                    undir[u] |= (1 << v)
                    undir[v] |= (1 << u)
                    o ^= lb
                reach2[u] = r
            # Find all QKs of size <= max_sz (max_sz == 2 for n=4,5!)
            qks = []
            for u in range(n):
                if reach2[u] == all_mask:
                    qks.append(1 << u)
            if max_sz >= 2:
                for u in range(n):
                    for v in range(u + 1, n):
                        if not ((undir[u] >> v) & 1) and ((reach2[u] | reach2[v]) == all_mask):
                            qks.append((1 << u) | (1 << v))
            assert qks, f"SQK CE at n={n}!"
            for c in range(n):
                ok_all2 = True
                all_hit = True
                for q in qks:
                    if (q >> c) & 1:
                        ok_all2 = False; break
                    # Check dist 1
                    hit_in = False
                    qm = q
                    while qm:
                        lb = qm & -qm
                        u = lb.bit_length() - 1
                        if (adj[u] >> c) & 1:
                            hit_in = True; break
                        qm ^= lb
                    if hit_in:
                        ok_all2 = False; break
                    if (q & adj[c]) == 0:
                        all_hit = False
                if ok_all2:
                    all2_cnt += 1
                    if all_hit:
                        all2_hit_cnt += 1
            return
        u, v = pairs[idx]
        rec(idx + 1)
        adj[u] |= (1 << v); rec(idx + 1); adj[u] ^= (1 << v)
        adj[v] |= (1 << u); rec(idx + 1); adj[v] ^= (1 << u)

    rec(0)
    print(f"EXHAUSTIVE n={n}: sf_oriented={sf_cnt}, all_dist2={all2_cnt}, all_dist2_hit_N+={all2_hit_cnt}")
    return all2_hit_cnt

assert exhaustive_check(4) == 0
assert exhaustive_check(5) == 0
print("PROVED EXHAUSTIVELY: n2 <= 5 has ZERO all_dist2_hit_N+ oriented source-free digraphs!")
