from fractions import Fraction

# 16 vertices:
# 0..3:   x_0, x_1, x_2, x_3
# 4..7:   k_0, k_1, k_2, k_3
# 8..11:  u_0, u_1, u_2, u_3
# 12..15: v_0, v_1, v_2, v_3

def build_g16():
    n = 16
    non_edges = set()
    def add_ne(a, b):
        non_edges.add((min(a,b), max(a,b)))
    add_ne(0, 2)
    add_ne(1, 3)
    for t in range(4):
        add_ne(t, 4 + t)           # x_t - k_t
        add_ne(t, 8 + t)           # x_t - u_t
        add_ne((t + 1) % 4, 8 + t) # x_{t+1} - u_t
        add_ne(t, 12 + t)          # x_t - v_t

    comp = [0] * n
    for a, b in non_edges:
        comp[a] |= 1 << b
        comp[b] |= 1 << a
    for a, b in non_edges:
        assert (comp[a] & comp[b]) == 0, f"Triangle in comp at {a},{b}"

    arcs = set()
    def add_arc(a, b):
        assert (min(a,b), max(a,b)) not in non_edges, f"Arc on non-edge {a}->{b}"
        assert (b, a) not in arcs, f"Conflict {a}->{b}"
        arcs.add((a, b))

    for t in range(4):
        xt = t
        xt1 = (t + 1) % 4
        xt2 = (t + 2) % 4
        xt3 = (t + 3) % 4
        kt = 4 + t
        ut = 8 + t
        ut_prev = 8 + (t - 1) % 4
        vt = 12 + t

        # 4-cycle: x_{t+1} -> x_t
        add_arc(xt1, xt)

        # Inside T_{x_t} = {x_{t+2}, k_t, u_t, u_{t-1}, v_t}:
        # k_t beats {u_t, v_t}; x_{t+2} beats {k_t, u_{t-1}}; u_t beats {x_{t+2}, u_{t-1}};
        # u_{t-1} beats {k_t}; v_t beats {x_{t+2}, u_{t-1}, u_t}? Wait: if v_t -> u_t, fine!
        add_arc(xt2, kt)
        add_arc(kt, ut)
        add_arc(ut, xt2)
        add_arc(ut_prev, kt)
        add_arc(ut, ut_prev)
        add_arc(xt2, ut_prev) # Note: this is x_{s+3} -> u_s for s = t-1!
        add_arc(kt, vt)
        add_arc(vt, xt2)
        add_arc(vt, ut_prev)
        add_arc(vt, ut)

        # Avoid k_t or x_t 2-covering x_{t+1}:
        # x_{t+1} beats k_t, k_{t-2}, v_t
        add_arc(xt1, kt)
        add_arc(xt1, 4 + (t - 2) % 4)
        add_arc(xt1, vt)
        # Also x_{t+3} -> v_t (Wait: v_t -> x_{t+2} already set, and x_{t+1} -> v_t set, x_t - v_t non-edge)
        # Check (x_{t+3}, v_t): if x_{t+3} -> v_t, could x_{t+3} -> v_t -> x_t? No, v_t - x_t non-edge!
        # Could v_t -> x_{t+3}? Then k_t -> v_t -> x_{t+3} (fine, x_{t+3} != x_{t+1}). Let's set x_{t+3} -> v_t!
        add_arc(xt3, vt)

    # Remaining pairs:
    # (k_t, k_s): tournament
    add_arc(4, 5); add_arc(5, 6); add_arc(6, 7); add_arc(7, 4)
    add_arc(4, 6); add_arc(5, 7)
    # (u_t, u_{t+2})
    add_arc(8, 10); add_arc(9, 11)
    # (k_t, u_s) for s = t+1, t+2: orient u_s -> k_t
    for t in range(4):
        add_arc(8 + (t + 1) % 4, 4 + t)
        add_arc(8 + (t + 2) % 4, 4 + t)
    # (v_t, v_s): tournament
    add_arc(12, 13); add_arc(13, 14); add_arc(14, 15); add_arc(15, 12)
    add_arc(12, 14); add_arc(13, 15)
    # (v_t, k_s) for s != t: orient v_t -> k_s (so k_s doesn't reach x_{s+1} via v_t!)
    for t in range(4):
        for s in range(4):
            if s != t:
                add_arc(12 + t, 4 + s)
    # (v_t, u_s) for s not in {t, t-1}: orient u_s -> v_t
    for t in range(4):
        add_arc(8 + (t + 1) % 4, 12 + t)
        add_arc(8 + (t + 2) % 4, 12 + t)

    adj = [0] * n
    for a, b in arcs:
        adj[a] |= 1 << b

    for u in range(n):
        for v in range(u + 1, n):
            assert ((adj[u] >> v) & 1) + ((adj[v] >> u) & 1) + ((u, v) in non_edges) == 1

    # Check SC
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                l = nxt & -nxt
                vis |= l
                q.append(l.bit_length() - 1)
                nxt ^= l
        assert vis == full, f"Not SC from {s}"

    # Weights: w(x_t)=1, w(k_t)=10, w(u_t)=2, w(v_t)=5
    w = [1]*4 + [10]*4 + [2]*4 + [5]*4
    def N1(m):
        r = m
        while m:
            l = m & -m
            r |= adj[l.bit_length() - 1]
            m ^= l
        return r
    def N2(m):
        return N1(N1(m))

    print("G_16^{4-cyc} adj =", adj)
    print("SC = True, oriented = True, alpha(D) = 2, Delta(D_bar) =", max(c.bit_count() for c in comp))
    for t in range(4):
        T = [i for i in range(n) if (comp[t] >> i) & 1]
        scores = []
        for k in T:
            cov = [i for i in T if i == k or ((adj[k] >> i) & 1)]
            scores.append((sum(w[i] for i in cov), len(cov) - 1, k))
        scores.sort(reverse=True)
        assert scores[0][2] == 4 + t and scores[0][0] > scores[1][0], f"Not strict unique max at t={t}: {scores}"
        pair = (1 << t) | (1 << (4 + t))
        miss = full ^ N2(pair)
        Z = [i for i in range(n) if (miss >> i) & 1]
        assert Z == [(t + 1) % 4], f"Unexpected Z at t={t}: {Z}"
        print(f"  x_{t}={t}: strict unique k_{t}={4+t} (w_cov={scores[0][0]} > runner-up {scores[1][0]}), Z_{{x_{t}}}={Z} -> next={(t+1)%4}")
    print("EXACT TIE-FREE 4-CYCLE 0 -> 1 -> 2 -> 3 -> 0 VERIFIED!")

build_g16()
