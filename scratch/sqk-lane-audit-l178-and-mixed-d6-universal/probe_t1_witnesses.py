from fractions import Fraction


def build_H(m, k, L):
    """Build H(m, k, L): L layers, each with m hubs H_i and m*k leaves B_i."""
    per = m + m * k
    n = L * per
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]

    def hub(i, j):
        return (i % L) * per + j

    def leaf(i, j, t):
        return (i % L) * per + m + j * k + t

    for i in range(L):
        for j in range(m):
            h = hub(i, j)
            for t in range(k):
                s = leaf(i, j, t)
                adj[h].add(s)
                radj[s].add(h)
                for j2 in range(m):
                    h2 = hub(i + 1, j2)
                    adj[s].add(h2)
                    radj[h2].add(s)
            for j2 in range(m):
                h2 = hub(i + 1, j2)
                adj[h].add(h2)
                radj[h2].add(h)
    return n, adj, radj


def build_H2(m, k, L):
    """Build H2(m, k, L) for k = m - 1: L layers, each with m hubs and C(m,2) W2-vertices."""
    assert k == m - 1
    pairs = [(a, b) for a in range(m) for b in range(a + 1, m)]
    per = m + len(pairs)
    n = L * per
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]

    def hub(i, j):
        return (i % L) * per + j

    def mid(i, idx):
        return (i % L) * per + m + idx

    for i in range(L):
        for j in range(m):
            h = hub(i, j)
            for j2 in range(m):
                h2 = hub(i + 1, j2)
                adj[h].add(h2)
                radj[h2].add(h)
        for idx, (a, b) in enumerate(pairs):
            s = mid(i, idx)
            for j in (a, b):
                h = hub(i, j)
                adj[h].add(s)
                radj[s].add(h)
            for j2 in range(m):
                h2 = hub(i + 1, j2)
                adj[s].add(h2)
                radj[h2].add(s)
    return n, adj, radj


def analyze_digraph(name, n, adj, radj):
    e = 1 if n % 2 == 0 else 0
    for u in range(n):
        assert len(radj[u]) >= 1, f"{name}: source at {u}"
        for w in adj[u]:
            assert u not in adj[w], f"{name}: digon {u}<->{w}"
    delta_plus = min(len(adj[u]) for u in range(n))
    Delta_plus = max(len(adj[u]) for u in range(n))
    delta_minus = min(len(radj[u]) for u in range(n))
    Delta_minus = max(len(radj[u]) for u in range(n))

    g = [sum(Fraction(1, len(radj[u])) for u in adj[x]) for x in range(n)]
    ell = [sum(1 for w in adj[x] if len(radj[w]) == 1) for x in range(n)]

    min_3B = None
    min_thm2S = None
    min_MFDE1 = None
    min_thm1_orig = None
    min_thm1_sharp = None
    min_W1exp = None

    for y in range(n):
        Ny = {y} | adj[y]
        S = {s for s in range(n) if s not in Ny and radj[s].issubset(Ny)}
        U = {u for s in S for u in adj[s] if u not in Ny and u not in S}

        val_3B = len(S) - len(U) - (len(adj[y]) + 2 + e)
        min_3B = val_3B if min_3B is None else min(min_3B, val_3B)

        lhs_2S = sum(1 - g[s] for s in S) + sum(
            Fraction(len(radj[u] & S), len(radj[u])) for u in Ny
        )
        lhs_2S_id = len(S) - sum(Fraction(len(radj[u] & S), len(radj[u])) for u in U)
        assert lhs_2S == lhs_2S_id
        val_2S = lhs_2S - (len(adj[y]) + 2 + e)
        min_thm2S = val_2S if min_thm2S is None else min(min_thm2S, val_2S)

        val_MFDE1 = sum(1 - g[s] for s in S) - (g[y] + 1 + e)
        min_MFDE1 = val_MFDE1 if min_MFDE1 is None else min(min_MFDE1, val_MFDE1)

        val_W1 = sum(1 - ell[s] for s in S) + (1 if (len(radj[y]) == 1 and radj[y].issubset(S)) else 0) - (len(adj[y]) + 2 + e)
        min_W1exp = val_W1 if min_W1exp is None else min(min_W1exp, val_W1)

        for s1 in S:
            c1 = len(adj[s1] & Ny)
            v1_orig = len(S) + c1 - (2 * len(adj[s1]) + 3 + 2 * e)
            v1_sharp = len(S) - (2 * len(adj[s1]) + 3 + 2 * e)
            min_thm1_orig = v1_orig if min_thm1_orig is None else min(min_thm1_orig, v1_orig)
            min_thm1_sharp = v1_sharp if min_thm1_sharp is None else min(min_thm1_sharp, v1_sharp)

    twins = 0
    for u in range(n):
        for v in range(n):
            if u != v and radj[v].issubset(radj[u]) and adj[u].issubset(adj[v]):
                twins += 1

    print(
        f"{name:12s} n={n:3d} (e={e}) d+=[{delta_plus},{Delta_plus}] d-=[{delta_minus},{Delta_minus}] "
        f"3B={str(min_3B):>4s} Thm2S={str(min_thm2S):>6s} MFDE1={str(min_MFDE1):>6s} "
        f"W1Exp={str(min_W1exp):>4s} Thm1(orig/sharp)={min_thm1_orig}/{min_thm1_sharp} twins={twins}"
    )


for name, builder, args in [
    ("H(3,5,4)", build_H, (3, 5, 4)),
    ("H(3,4,5)", build_H, (3, 4, 5)),
    ("H(3,3,4)", build_H, (3, 3, 4)),
    ("H(3,2,5)", build_H, (3, 2, 5)),
    ("H2(8,7,4)", build_H2, (8, 7, 4)),
]:
    n, adj, radj = builder(*args)
    analyze_digraph(name, n, adj, radj)

n, adj, radj = build_H(3, 5, 4)
Q = {0, 1, 2, 36, 37, 38}
for u in Q:
    for w in adj[u]:
        assert w not in Q
r1 = Q | {w for u in Q for w in adj[u]}
r2 = r1 | {w for u in r1 for w in adj[u]}
assert len(r2) == n
print(f"H(3,5,4) explicit indep QK: |Q|={len(Q)}/{n} (2|Q|={2*len(Q)} << {n})")
