from fractions import Fraction

def verify_tournament(name, n, adj, w):
    """Exact Fraction verification of Exist-CL, Source-SCC(T[B]), King(T[B]) on a strict tournament."""
    # Check strict tournament (loopless, exactly one arc between every unordered pair)
    for i in range(n):
        assert not ((adj[i] >> i) & 1), f"Loop at {i}"
        for j in range(i + 1, n):
            ij = (adj[i] >> j) & 1
            ji = (adj[j] >> i) & 1
            assert ij + ji == 1, f"Not strict tournament on ({i},{j}): ij={ij}, ji={ji}"
    W = sum(w)
    assert W > 0
    cov = []
    G = []
    B = []
    for i in range(n):
        c = w[i] + sum(w[j] for j in range(n) if (adj[i] >> j) & 1)
        cov.append(Fraction(c, W))
        if 2 * c >= W:
            G.append(i)
        else:
            B.append(i)

    def kings(subset):
        M = sum(1 << u for u in subset)
        ks = []
        for u in subset:
            out1 = adj[u] & M
            reach = (1 << u) | out1
            for y in subset:
                if (out1 >> y) & 1:
                    reach |= (adj[y] & M)
            if (reach & M) == M:
                ks.append(u)
        return ks

    best_exist = Fraction(-1)
    best_v = -1
    for v in range(n):
        Hv = [u for u in range(n) if u != v and not ((adj[v] >> u) & 1)]
        if not Hv:
            bl = cov[v]
        else:
            Kv = kings(Hv)
            bl = max(cov[u] for u in Kv)
        if bl > best_exist:
            best_exist = bl
            best_v = v

    print(f"[{name}] n={n}, W={W}, |G|={len(G)} (G={G}), |B|={len(B)}")
    print(f"  max cov(B) = {max(cov[b] for b in B)} ({float(max(cov[b] for b in B)):.6f})")
    print(f"  min cov(G) = {min(cov[g] for g in G)} ({float(min(cov[g] for g in G)):.6f})")
    print(f"  Exist-CL best_lift = {best_exist} ({float(best_exist):.6f}) at v={best_v} -> {'REFUTED (< 1/2)!' if best_exist < Fraction(1, 2) else 'HOLDS (>= 1/2)'}")
    return best_exist

def build_counterexample(mx, my, a, c, g0):
    """
    Construct strict tournament on n = 1 + (2*mx+1) + (2*my+1) + (2*mx+1) vertices:
      - vertex 0: g (weight g0)
      - X = [1 .. nx]: regular tournament R_{nx}, nx = 2*mx+1, weight a each
      - Y0 = [1+nx .. nx+ny]: regular tournament R_{ny}, ny = 2*my+1, weight c each
      - Y1 = [1+nx+ny .. 2*nx+ny]: tournament on nx vertices, weight 0 each
    We want:
      - g -> X, Y0 -> g, Y1 -> g
      - Y0 -> Y1
      - Each x_i in X beats k_x vertices of Y0, each u_j in Y0 beats k_y vertices of X,
        with nx * k_x + ny * k_y = nx * ny.
      - For each x_i in X, y_i in Y1 beats {x_i} U N^-_X(x_i) (size mx+1) and loses to N^+_X(x_i).
    """
    nx = 2 * mx + 1
    ny = 2 * my + 1
    n = 1 + nx + ny + nx
    adj = [0] * n
    w = [0] * n
    w[0] = g0
    X = list(range(1, 1 + nx))
    Y0 = list(range(1 + nx, 1 + nx + ny))
    Y1 = list(range(1 + nx + ny, 1 + nx + ny + nx))
    for x in X: w[x] = a
    for u in Y0: w[u] = c
    for y in Y1: w[y] = 0

    def add_arc(u, v):
        adj[u] |= (1 << v)

    # g -> X, Y0 -> g, Y1 -> g
    for x in X: add_arc(0, x)
    for u in Y0: add_arc(u, 0)
    for y in Y1: add_arc(y, 0)

    # Y0 -> Y1
    for u in Y0:
        for y in Y1:
            add_arc(u, y)

    # Regular circulant tournament on X: i -> (i + d) % nx for d = 1..mx
    for i in range(nx):
        for d in range(1, mx + 1):
            add_arc(X[i], X[(i + d) % nx])

    # Regular circulant tournament on Y0: j -> (j + d) % ny for d = 1..my
    for j in range(ny):
        for d in range(1, my + 1):
            add_arc(Y0[j], Y0[(j + d) % ny])

    # Arbitrary tournament on Y1 (say regular circulant)
    for i in range(nx):
        for d in range(1, mx + 1):
            add_arc(Y1[i], Y1[(i + d) % nx])

    # Y1 vs X: y_i beats x_i and N^-_X(x_i); N^+_X(x_i) beats y_i
    for i in range(nx):
        for j in range(nx):
            if (adj[X[i]] >> X[j]) & 1:
                add_arc(X[j], Y1[i])  # x_j in N^+_X(x_i) beats y_i
            else:
                add_arc(Y1[i], X[j])  # y_i beats x_i and N^-_X(x_i)

    # Cross-arcs between X and Y0: find optimal balanced orientation!
    # We need max_{x in X} out_Y0(x) * c + (mx+1)*a < W/2
    # and max_{u in Y0} out_X(u) * a + (my+1)*c + g0 < W/2.
    W = g0 + nx * a + ny * c
    # Max allowed out_Y0(x): floor((W - 1)/2 - (mx+1)*a) // c
    max_kx = ((W - 1) // 2 - (mx + 1) * a) // c
    max_ky = ((W - 1) // 2 - (my + 1) * c - g0) // a
    if max_kx < 0 or max_ky < 0 or nx * max_kx + ny * max_ky < nx * ny:
        return None
    # Check Y1 condition: g0 + (mx + 1) * a < W/2
    if 2 * (g0 + (mx + 1) * a) >= W:
        return None
    # Check G condition: g0 + nx * a >= W/2
    if 2 * (g0 + nx * a) < W:
        return None

    # Construct bipartite orientation with out_Y0(x) <= max_kx and out_X(u) <= max_ky
    # Simply assign each x_i to beat k_x = min(ny, max_kx) vertices of Y0 cyclically!
    # Wait: distribute evenly so every u in Y0 has in-degree floor(nx*kx/ny) or ceil(nx*kx/ny),
    # hence out-degree in X is nx - floor(nx*kx/ny) <= max_ky!
    kx = min(ny, max_kx)
    # Check if ceil(nx - nx*kx/ny) <= max_ky
    # Equivalent to floor(nx*kx/ny) >= nx - max_ky
    if (nx * kx) // ny < nx - max_ky:
        return None

    # Use cyclic assignment: edge (i, j) goes X->Y0 for the first kx values of (j - i) or balanced!
    # Even simpler: total arcs X->Y0 = nx * kx. Assign the first (nx * kx) pairs in diagonal order:
    # Actually, to guarantee every i has degree kx and every j has degree floor/ceil(nx*kx/ny),
    # just list (i, (i*kx + t) % ny) for i in 0..nx-1, t in 0..kx-1?
    # Note: since kx <= ny, for fixed i, (i*kx + t) % ny are kx distinct j's,
    # and across all i, total hits of each j differ by at most 1!
    x_beats_y = [[False] * ny for _ in range(nx)]
    for i in range(nx):
        for t in range(kx):
            j = (i * kx + t) % ny
            x_beats_y[i][j] = True
    for i in range(nx):
        for j in range(ny):
            if x_beats_y[i][j]:
                add_arc(X[i], Y0[j])
            else:
                add_arc(Y0[j], X[i])

    return n, adj, w

# Search for SMALLEST n!
best = None
for n_target in range(7, 40):
    found = False
    for mx in range(1, 10):
        nx = 2 * mx + 1
        for my in range(0, 10):
            ny = 2 * my + 1
            if 1 + 2 * nx + ny != n_target:
                continue
            for a in range(1, 25):
                for c in range(1, 25):
                    for g0 in range(1, 30):
                        res = build_counterexample(mx, my, a, c, g0)
                        if res is not None:
                            n, adj, w = res
                            print(f"FOUND at n={n} (nx={nx}, ny={ny}, a={a}, c={c}, g0={g0})!")
                            val = verify_tournament(f"T_ExistCL_{n}", n, adj, w)
                            if val < Fraction(1, 2):
                                # Also test strictly positive weights w' = M*w + 1!
                                for M in [10, 100, 1000]:
                                    w_pos = [M * x + 1 for x in w]
                                    val_pos = verify_tournament(f"T_ExistCL_{n}_pos_M{M}", n, adj, w_pos)
                                    if val_pos < Fraction(1, 2):
                                        break
                                found = True
                                break
                    if found: break
                if found: break
            if found: break
        if found: break
    if found:
        break
