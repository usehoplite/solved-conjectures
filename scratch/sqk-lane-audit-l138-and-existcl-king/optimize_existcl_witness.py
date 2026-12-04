from fractions import Fraction

def build_general(nx, ny, a, c, g0):
    """
    Allow BOTH even and odd nx, ny!
    On X (size nx), use circulant with out-degree floor((nx-1)/2) or ceil((nx-1)/2):
    Wait: for even nx = 2m, max out-degree is m, min is m-1; closed out-degree is at most m+1,
    and in-degree is at most m (so {x} U N^-_X(x) has size at most m+1).
    """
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

    for x in X: add_arc(0, x)
    for u in Y0: add_arc(u, 0)
    for y in Y1: add_arc(y, 0)
    for u in Y0:
        for y in Y1:
            add_arc(u, y)

    # Nearly-regular tournament on X: for i < j, i->j if (j - i) % nx <= (nx-1)//2 (and for even nx, half of diameter edges)
    def make_near_reg(verts):
        k = len(verts)
        for i in range(k):
            for j in range(i + 1, k):
                d = (j - i) % k
                if k % 2 == 1:
                    if d <= (k - 1) // 2:
                        add_arc(verts[i], verts[j])
                    else:
                        add_arc(verts[j], verts[i])
                else:
                    if d < k // 2:
                        add_arc(verts[i], verts[j])
                    elif d > k // 2:
                        add_arc(verts[j], verts[i])
                    else:
                        # diameter edge (i, i + k/2)
                        if i % 2 == 0:
                            add_arc(verts[i], verts[j])
                        else:
                            add_arc(verts[j], verts[i])

    make_near_reg(X)
    make_near_reg(Y0)
    make_near_reg(Y1)

    for i in range(nx):
        for j in range(nx):
            if (adj[X[i]] >> X[j]) & 1:
                add_arc(X[j], Y1[i])
            else:
                add_arc(Y1[i], X[j])

    W = g0 + nx * a + ny * c
    if 2 * (g0 + nx * a) < W:
        return None
    # Check Y1
    for i in range(nx):
        deg_x = sum(1 for j in range(nx) if (adj[Y1[i]] >> X[j]) & 1)
        if 2 * (g0 + deg_x * a) >= W:
            return None
    # Max out-deg allowed for each x_i in Y0 and each u_j in X
    cap_x = []
    for i in range(nx):
        dx = 1 + sum(1 for j in range(nx) if (adj[X[i]] >> X[j]) & 1)
        mx_k = ((W - 1) // 2 - dx * a) // c
        if mx_k < 0: return None
        cap_x.append(min(ny, mx_k))
    cap_y = []
    for j in range(ny):
        dy = 1 + sum(1 for l in range(ny) if (adj[Y0[j]] >> Y0[l]) & 1)
        my_k = ((W - 1) // 2 - dy * c - g0) // a
        if my_k < 0: return None
        cap_y.append(min(nx, my_k))

    # Need orientation of K_{nx, ny} with out_Y0(x_i) <= cap_x[i] and out_X(u_j) <= cap_y[j]
    # Equivalently in_X(u_j) = nx - out_X(u_j) >= nx - cap_y[j] =: req_y[j].
    req_y = [nx - cy for cy in cap_y]
    if sum(cap_x) < sum(req_y):
        return None
    # Greedy Gale-Ryser assignment: assign each x_i to cap_x[i] vertices of Y0 with largest remaining req_y!
    rem = list(req_y)
    x_beats_y = [[False] * ny for _ in range(nx)]
    for i in range(nx):
        order = sorted(range(ny), key=lambda j: -rem[j])
        for j in order[:cap_x[i]]:
            x_beats_y[i][j] = True
            rem[j] -= 1
    if max(rem) > 0:
        return None
    for i in range(nx):
        for j in range(ny):
            if x_beats_y[i][j]: add_arc(X[i], Y0[j])
            else: add_arc(Y0[j], X[i])
    return n, adj, w

def exact_eval(n, adj, w):
    W = sum(w)
    cov = [Fraction(w[i] + sum(w[j] for j in range(n) if (adj[i] >> j) & 1), W) for i in range(n)]
    G = [i for i in range(n) if cov[i] >= Fraction(1, 2)]
    B = [i for i in range(n) if cov[i] < Fraction(1, 2)]
    best = Fraction(-1)
    for v in range(n):
        Hv = [u for u in range(n) if u != v and not ((adj[v] >> u) & 1)]
        if not Hv:
            bl = cov[v]
        else:
            M = sum(1 << u for u in Hv)
            bl = Fraction(-1)
            for u in Hv:
                out1 = adj[u] & M
                reach = (1 << u) | out1
                for y in Hv:
                    if (out1 >> y) & 1:
                        reach |= (adj[y] & M)
                if (reach & M) == M:
                    if cov[u] > bl: bl = cov[u]
        if bl > best: best = bl
    return best, G, B

# Search smallest n across all nx, ny >= 3!
for n_target in range(10, 29):
    found = False
    for nx in range(3, 12):
        ny = n_target - 1 - 2 * nx
        if ny < 1: continue
        for a in range(1, 25):
            for c in range(1, 25):
                for g0 in range(1, 30):
                    res = build_general(nx, ny, a, c, g0)
                    if res is not None:
                        n, adj, w = res
                        best, G, B = exact_eval(n, adj, w)
                        if best < Fraction(1, 2):
                            w_pos = [100 * x + 1 for x in w]
                            best_pos, Gp, Bp = exact_eval(n, adj, w_pos)
                            print(f"SMALLEST FOUND: n={n} (nx={nx}, ny={ny}, a={a}, c={c}, g0={g0})")
                            print(f"  w>=0: W={sum(w)}, |G|={len(G)}, Exist-CL={best} ({float(best):.6f})")
                            print(f"  w>0 : W={sum(w_pos)}, |G|={len(Gp)}, Exist-CL={best_pos} ({float(best_pos):.6f})")
                            found = True
                            break
                if found: break
            if found: break
        if found: break
    if found:
        break

# Also check larger family member approaching 2*sqrt(3) - 3 = 0.4641016
# Use t = 0.1547, C = 0.2265, A = 0.6188 -> scale by 1000: g0=155, A=619, C=226
for nx, ny, a, c, g0 in [(21, 15, 29, 15, 155), (31, 21, 20, 11, 155)]:
    res = build_general(nx, ny, a, c, g0)
    if res is not None:
        n, adj, w = res
        best, G, B = exact_eval(n, adj, w)
        print(f"Large member n={n} (nx={nx}, ny={ny}): Exist-CL = {best} ({float(best):.6f}) vs limit 2*sqrt(3)-3 = {2*3**0.5-3:.6f}")
