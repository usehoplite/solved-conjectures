from fractions import Fraction

# 12 vertices:
# 0..3: x_0, x_1, x_2, x_3
# 4..7: k_0, k_1, k_2, k_3
# 8..11: u_0, u_1, u_2, u_3

def build_4cycle():
    n = 12
    # Non-edges:
    non_edges = set()
    def add_ne(a, b):
        non_edges.add((min(a,b), max(a,b)))
    add_ne(0, 2)
    add_ne(1, 3)
    for t in range(4):
        add_ne(t, 4 + t)           # x_t - k_t
        add_ne(t, 8 + t)           # x_t - u_t
        add_ne((t + 1) % 4, 8 + t) # x_{t+1} - u_t

    # Check triangle-free complement
    comp = [0] * n
    for a, b in non_edges:
        comp[a] |= 1 << b
        comp[b] |= 1 << a
    for a, b in non_edges:
        assert (comp[a] & comp[b]) == 0, f"Triangle in comp at {a},{b}"

    # Required arcs:
    arcs = set()
    def add_arc(a, b):
        assert (min(a,b), max(a,b)) not in non_edges, f"Arc on non-edge {a}->{b}"
        assert (b, a) not in arcs, f"Conflict arc {a}->{b} vs {b}->{a}"
        arcs.add((a, b))

    for t in range(4):
        xt = t
        xt1 = (t + 1) % 4
        xt2 = (t + 2) % 4
        kt = 4 + t
        ut = 8 + t
        ut_prev = 8 + (t - 1) % 4
        # Cycle: x_{t+1} -> x_t
        add_arc(xt1, xt)
        # Inside T_{x_t} = {x_{t+2}, k_t, u_t, u_{t-1}}:
        # x_{t+2} -> k_t, k_t -> u_t, u_t -> x_{t+2}, u_{t-1} -> k_t, u_t -> u_{t-1}
        add_arc(xt2, kt)
        add_arc(kt, ut)
        add_arc(ut, xt2)
        add_arc(ut_prev, kt)
        add_arc(ut, ut_prev)
        # x_{t+1} -> k_t (so k_t doesn't beat x_{t+1})
        add_arc(xt1, kt)

    # Check if we can orient ALL remaining pairs so that:
    # For each t: NO vertex y in N^+(x_t) U N^+(k_t) beats x_{t+1}!
    # Currently, who is in N^+(x_t)?
    #   x_t -> x_{t-1}, x_t -> k_{t-1}, x_t -> k_{t-2} (wait: x_{t+2} -> k_t means x_t -> k_{t-2}!)
    # Let's check if ANY of {x_{t-1}, k_{t-1}, k_{t-2}} beats x_{t+1}!
    #   x_{t-1} - x_{t+1}: non-edge!
    #   k_{t-1}: we set x_t -> k_{t-1}, what about k_{t-1} vs x_{t+1}? x_{t+1} -> k_{t-1} (since (t-1)+2 = t+1 -> k_{t-1})! SAFE!
    #   k_{t-2}: what about k_{t-2} vs x_{t+1}? (t-2)+3 = t+1! We haven't oriented (k_{t-2}, x_{t+1}) yet! Set x_{t+1} -> k_{t-2}!!
    for t in range(4):
        xt1 = (t + 1) % 4
        kt_m2 = 4 + (t - 2) % 4
        # Wait: (xt1, kt_m2) is (x_{t+1}, k_{t+2}) = (x_{s-1}, k_s) for s = t+2!
        # So set x_{s-1} -> k_s for all s!
        add_arc(xt1, kt_m2)

    # Now check ALL remaining unoriented pairs:
    # 1. (u_t, x_{t+3}) = (u_t, x_{t-1}): currently unoriented!
    #    Since k_t -> u_t, we MUST NOT have u_t -> x_{t+1} (Wait: u_t - x_{t+1} is a non-edge!).
    #    What about x_{t-1}? If x_{t-1} -> u_t, then u_t is in N^+(x_{t-1}), so we'd need x_t not beaten by u_t (u_t - x_t is non-edge!).
    #    If u_t -> x_{t-1}, then k_t -> u_t -> x_{t-1} (fine, x_{t-1} != x_{t+1}!).
    #    Wait: if u_t -> x_{t-1}, could x_s -> u_t -> x_{s+1}? Only if s = t-2, i.e., x_{t+2} -> u_t! No, u_t -> x_{t+2}!
    #    So set u_t -> x_{t-1} (or x_{t-1} -> u_t)! Let's set u_t -> x_{t-1}!
    for t in range(4):
        add_arc(8 + t, (t - 1) % 4)

    # 2. (k_t, k_s) for t != s:
    #    k_t has x_s -> k_t for all s != t! So k_t is in N^+(x_s) for all s != t!
    #    Does k_t beat ANY x_r? NO! Every x_r (r != t) beats k_t! So k_t's arcs to other k_s don't create 2-paths to any x_r!
    #    Just orient k_0 -> k_1 -> k_2 -> k_3 -> k_0, k_0 -> k_2, k_1 -> k_3!
    add_arc(4, 5); add_arc(5, 6); add_arc(6, 7); add_arc(7, 4)
    add_arc(4, 6); add_arc(5, 7)

    # 3. (u_t, u_{t+2}): u_0 -> u_2, u_1 -> u_3
    add_arc(8, 10); add_arc(9, 11)

    # 4. (k_t, u_s) for s not in {t, t-1}: i.e., s = t+1 and s = t+2!
    #    To avoid k_t -> u_s -> x_{t+1}:
    #      for s = t+1: u_{t+1} -> x_{t+3}, u_{t+1} - x_{t+1} is non-edge! Still safer: orient u_s -> k_t!
    #      for s = t+2: u_{t+2} -> x_{t+1} (since (t+2)-1 = t+1)! So we MUST orient u_{t+2} -> k_t!!
    for t in range(4):
        add_arc(8 + (t + 1) % 4, 4 + t)
        add_arc(8 + (t + 2) % 4, 4 + t)

    # Build adj bitmask
    adj = [0] * n
    for a, b in arcs:
        adj[a] |= 1 << b

    # Verify every pair is either arc or non-edge
    for u in range(n):
        for v in range(u + 1, n):
            e1 = (adj[u] >> v) & 1
            e2 = (adj[v] >> u) & 1
            ne = (u, v) in non_edges
            assert e1 + e2 + ne == 1, f"Pair ({u},{v}): e1={e1}, e2={e2}, ne={ne}"

    # Check weights: w(x_t) = 1, w(u_t) = 1, w(k_t) = 10!
    # Wait: inside T_{x_t} = {x_{t+2}, k_t, u_t, u_{t-1}}:
    #   N^+_{T}[k_t] = {k_t, u_t} -> weight 11
    #   N^+_{T}[u_t] = {u_t, x_{t+2}, u_{t-1}} -> weight 3
    #   N^+_{T}[x_{t+2}] = {x_{t+2}, k_t} -> weight 11!
    #   To break tie strictly in favor of k_t over x_{t+2}: set w(u_t) = 2, w(x_t) = 1, w(k_t) = 10!
    #   Then:
    #     N^+_{T}[k_t] = {k_t, u_t} -> weight 12
    #     N^+_{T}[x_{t+2}] = {x_{t+2}, k_t} -> weight 11
    #     N^+_{T}[u_t] = {u_t, x_{t+2}, u_{t-1}} -> weight 5
    #     N^+_{T}[u_{t-1}] = {u_{t-1}, k_t} -> weight 12 -> make w(x_t)=1, w(u_t)=2? No! u_{t-1} ALSO beats k_t!
    #   WAIT A SECOND!! Look at N^+_T[u_{t-1}] vs N^+_T[k_t]:
    #     k_t beats u_t, so w(N^+[k_t]) = w(k_t) + w(u_t).
    #     u_{t-1} beats k_t, so w(N^+[u_{t-1}]) = w(u_{t-1}) + w(k_t) (+ maybe w(x_{t+2}) if u_{t-1} -> x_{t+2}!).
    #   OH!! Look at that:
    #     w(N^+[k_t]) > w(N^+[u_{t-1}])  <==>  w(u_t) > w(u_{t-1}) (+ w(x_{t+2}) if u_{t-1}->x_{t+2})!!
    #   WAIT A SECOND!! SUM THAT OVER t = 0, 1, 2, 3!!
    #     w(u_0) > w(u_3)
    #     w(u_1) > w(u_0)
    #     w(u_2) > w(u_1)
    #     w(u_3) > w(u_2)
    #   IMPOSSIBLE WITH STRICT >!!
    #   WHAT ABOUT EQUALITY (TIE-BREAK ON OUT-DEGREE d^+_{T_{x_t}})?!
    #   Let's check w(u_0) = w(u_1) = w(u_2) = w(u_3) = 2, w(x_t) = 1, w(k_t) = 10!
    #   Check d^+_{T_{x_t}}(k_t) vs d^+_{T_{x_t}}(u_{t-1}):
    #     If we orient x_{t+2} -> u_{t-1} (instead of u_{t-1} -> x_{t+2}!), wait:
    #     u_{t-1} -> x_{(t-1)-1} = x_{t-2} = x_{t+2} was arbitrary! We CAN orient x_{t+2} -> u_{t-1}!!
    #   And can k_t have HIGHER out-degree in T_{x_t} than u_{t-1}?
    #     Add ONE extra vertex z_t in T_{x_t} beaten by k_t (and beating u_{t-1})!
    #   FIRST let's check what Z_{x_t} is on our 12-vertex graph!
    w = [1, 1, 1, 1, 10, 10, 10, 10, 2, 2, 2, 2]
    full = (1 << n) - 1
    def N1(m):
        r = m
        while m:
            l = m & -m
            r |= adj[l.bit_length() - 1]
            m ^= l
        return r
    def N2(m):
        return N1(N1(m))
    for t in range(4):
        pair = (1 << t) | (1 << (4 + t))
        miss = full ^ N2(pair)
        print(f"t={t}: Q={{x_{t}, k_{t}}}, misses = {[i for i in range(n) if (miss >> i) & 1]}")
        T = [i for i in range(n) if (comp[t] >> i) & 1]
        for k in T:
            cov = [i for i in T if i == k or ((adj[k] >> i) & 1)]
            print(f"   in T_{{x_{t}}}, k={k}: cov={cov}, w_cov={sum(w[i] for i in cov)}, d+={len(cov)-1}")

build_4cycle()
