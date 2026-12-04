#!/usr/bin/env python3
"""Construct exact refutations of Max-|Y| KLS selection:
1. Max-|Y| K1 fails (oriented, 0 digons, n=67).
2. Max-|Y| {K1, Q(W)} fails (oriented, 0 digons).
"""
import sys
sys.path.insert(0, "scratch/sqk-lane-kls-y-peeling")
from test_gadgets import make_digraph, is_source_free, is_acyclic_and_kernel, is_maximal_acyclic, is_qk, Nplus, Npp_closed

def build_maxY_K1_fail(k=21, m=9, d=4):
    """
    r = 0
    Y = 1..k (regular cyclic tournament T_k: i -> i+1..i+(k-1)//2 mod k)
    U = k+1..k+m (regular cyclic tournament T_m)
    T2 = m*d sinks (d private sinks per u in U)
    Arcs:
      r -> Y
      Y: T_k
      U: T_m
      U -> r
      Y[i] -> U[i] for i in 0..m-1 (so every u in U has in-neighbor in Y cap B!)
      U[j] -> T2[j] (d sinks)
    Wait: in B, we want B to contain {r}, T2, and a maximal acyclic subset of Y (size (k+1)//2,
    wait: in cyclic T_k, vertices 0..(k-1)//2 induce a transitive tournament!).
    For every u in U to close a cycle with B, we need u's in-neighbor Y[j] to be in B!
    Since m = 9 <= (k+1)//2 = 11, Y[0..m-1] ARE ALL IN B!!
    """
    assert k % 2 == 1 and m % 2 == 1 and m <= (k + 1) // 2
    arcs = []
    r = 0
    Y = list(range(1, 1 + k))
    U = list(range(1 + k, 1 + k + m))
    cur = 1 + k + m
    T_groups = []
    for j in range(m):
        grp = list(range(cur, cur + d))
        cur += d
        T_groups.append(grp)
    n = cur

    for y in Y:
        arcs.append((r, y))
    for i in range(k):
        for step in range(1, (k - 1) // 2 + 1):
            arcs.append((Y[i], Y[(i + step) % k]))
    for i in range(m):
        for step in range(1, (m - 1) // 2 + 1):
            arcs.append((U[i], U[(i + step) % m]))
    for j in range(m):
        arcs.append((Y[j], U[j]))
        arcs.append((U[j], r))
        for t in T_groups[j]:
            arcs.append((U[j], t))

    n, out, inn = make_digraph(n, arcs)
    assert is_source_free(n, out, inn)
    # Maximal acyclic B containing r, Y[0..(k-1)//2], T2:
    B = {r} | set(Y[:(k + 1) // 2]) | {t for g in T_groups for t in g}
    assert is_maximal_acyclic(B, n, out, inn)
    _, R = is_acyclic_and_kernel(B, out, inn)
    Y_set = Nplus(R, out)
    assert Y_set == set(Y)
    # Prove analytically & verify: for ANY independent set R' in D:
    # Case 1: r in R'. Since r -> Y and U -> r, R' cannot contain any vertex of Y or U!
    #   So R' <= {r} U T2, hence N^+(R') = N^+(r) = Y (size k).
    # Case 2: r not in R'. Since Y = T_k and U = T_m are tournaments, |R' cap Y| <= 1 and |R' cap U| <= 1!
    #   Sinks in T2 have out-degree 0.
    #   Max |N^+(R')| over all indep R' avoiding r = max over (y in Y u {None}, u in U u {None}, no arc between y,u) of |N^+(y) U N^+(u)|!
    max_Y_no_r = 0
    for y in Y + [None]:
        for u in U + [None]:
            if y is not None and u is not None and (u in out[y] or y in out[u]):
                continue
            s = set()
            if y is not None: s |= out[y]
            if u is not None: s |= out[u]
            max_Y_no_r = max(max_Y_no_r, len(s))
    K1 = {r} | {t for g in T_groups for t in g}
    assert is_qk(K1, set(range(n)), out)
    print(f"Max-|Y| K1 refutation (k={k}, m={m}, d={d}): n={n} (half={n//2}), |Y(r)|={k}, max|N^+(R')| without r={max_Y_no_r}, |K1|={len(K1)} > {n//2}")
    assert k > max_Y_no_r and len(K1) > n // 2

build_maxY_K1_fail(21, 9, 4)

def build_maxY_K1_QW_fail(k=85, m=11, d=18, s_each=1):
    """
    Same structure, PLUS s_each private sinks in S2' for each y in Y (total |S2'| = k * s_each)!
    Wait: check max|N^+(R')| without r:
      d^+(y) <= (k-1)//2 + 1 + s_each
      d^+(u) <= (m-1)//2 + 1 + d
      Need k > (k-1)//2 + 1 + s_each + (m-1)//2 + 1 + d
        <=> (k+1)//2 > s_each + (m-1)//2 + d + 2
        <=> k > 2*s_each + m + 2*d + 3.
    Check K1 and Q(W) with |S2'| = k * s_each, |T2| = m * d, n = 1 + k + m + k*s_each + m*d:
      |K1| = 1 + m*d > n/2  <=>  m*d > k*(1 + s_each) + m
      |Q(W)| = 1 + k*s_each + ((m-1)//2)*d > n/2  <=>  k*(s_each - 1) > d + m + 1.
    AHA!! Look at that second inequality: we need s_each >= 2!
    Try s_each = 2:
      1. k > m + 2*d + 7
      2. m*d > 3*k + m
      3. k > d + m + 1
    Plug m = 11, d = 24:
      1. k > 11 + 48 + 7 = 66  => try k = 69
      2. m*d = 264 > 3*69 + 11 = 218  YES!!
      3. k = 69 > 24 + 11 + 1 = 36    YES!!
    CHECK n = 1 + 69 + 11 + 138 + 264 = 483 (half = 241)!
      |K1| = 1 + 264 = 265 > 241!
      |Q(W)| = 1 + 138 + 5*24 = 259 > 241!
      |Y(r)| = 69, max|N^+(R')| without r <= (34 + 1 + 2) + (5 + 1 + 24) = 37 + 30 = 67 < 69!!
    WHOA!! LET'S VERIFY IT EXACTLY!!
    """
    assert k % 2 == 1 and m % 2 == 1 and m <= (k + 1) // 2
    arcs = []
    r = 0
    Y = list(range(1, 1 + k))
    U = list(range(1 + k, 1 + k + m))
    cur = 1 + k + m
    S_groups = [list(range(cur + i*s_each, cur + (i+1)*s_each)) for i in range(k)]
    cur += k * s_each
    T_groups = [list(range(cur + j*d, cur + (j+1)*d)) for j in range(m)]
    cur += m * d
    n = cur

    for y in Y:
        arcs.append((r, y))
    for i in range(k):
        for step in range(1, (k - 1) // 2 + 1):
            arcs.append((Y[i], Y[(i + step) % k]))
        for s in S_groups[i]:
            arcs.append((Y[i], s))
    for j in range(m):
        for step in range(1, (m - 1) // 2 + 1):
            arcs.append((U[j], U[(j + step) % m]))
        arcs.append((Y[j], U[j]))
        arcs.append((U[j], r))
        for t in T_groups[j]:
            arcs.append((U[j], t))

    n, out, inn = make_digraph(n, arcs)
    assert is_source_free(n, out, inn)
    B = {r} | set(Y[:(k + 1) // 2]) | {s for g in S_groups for s in g} | {t for g in T_groups for t in g}
    assert is_maximal_acyclic(B, n, out, inn)
    _, R = is_acyclic_and_kernel(B, out, inn)
    Y_set = Nplus(R, out)
    assert Y_set == set(Y)

    max_Y_no_r = 0
    for y in Y + [None]:
        for u in U + [None]:
            if y is not None and u is not None and (u in out[y] or y in out[u]):
                continue
            s = set()
            if y is not None: s |= out[y]
            if u is not None: s |= out[u]
            max_Y_no_r = max(max_Y_no_r, len(s))

    K1 = {r} | {t for g in T_groups for t in g}
    assert is_qk(K1, set(range(n)), out)
    # Since D[U] = T_m is a tournament, every QK W of D[U] is a single vertex {u_j}!
    # Check every single vertex {u_j}:
    R0 = {r}
    Rrem = R - R0
    min_QW = 10**9
    for u in U:
        W = {u}
        assert is_qk(W, set(U), out)
        R1 = R0 - Nplus(W, out) # empty since u -> r!
        Slost = Rrem - Npp_closed(W | R1, out)
        QW = W | R1 | Slost
        assert is_qk(QW, set(range(n)), out)
        min_QW = min(min_QW, len(QW))

    print(f"Max-|Y| {{K1, QW}} refutation (k={k}, m={m}, d={d}, s_each={s_each}): n={n} (half={n//2}), "
          f"|Y(r)|={k} > max_no_r={max_Y_no_r}, |K1|={len(K1)}, min|QW|={min_QW}")
    assert k > max_Y_no_r and len(K1) > n // 2 and min_QW > n // 2

build_maxY_K1_QW_fail(69, 11, 24, 2)
# Also test smaller parameters!
for m in (9, 11):
    for d in range(12, 26):
        for k in range(21, 75, 2):
            if m <= (k + 1) // 2 and k > m + 2*d + 7 and m*d > 3*k + m and k > d + m + 1:
                n_est = 1 + k + m + 2*k + m*d
                print(f"  Candidate smaller: k={k}, m={m}, d={d}, n={n_est}")
                break
        else:
            continue
        break
