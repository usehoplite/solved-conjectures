import random

def check_digraph(n, adj, name="", num_orders=20):
    # adj[u] = set of out-neighbors
    in_adj = [set() for _ in range(n)]
    digons = 0
    trans_out = 0
    for u in range(n):
        for w in adj[u]:
            in_adj[w].add(u)
            if u in adj[w]:
                digons += 1
        for w in adj[u]:
            if adj[u] & adj[w]:
                trans_out += 1
    digons //= 2
    d_in = [len(in_adj[u]) for u in range(n)]
    d_out = [len(adj[u]) for u in range(n)]
    if min(d_in) == 0 or min(d_out) == 0:
        print(f"{name}: NOT source-free/sink-free (min_in={min(d_in)}, min_out={min(d_out)})")
        return None
    e = 1 if n % 2 == 0 else 0
    min_thm21p = 10**9
    clean_dom_fails = 0
    min_uplus = 10**9

    # Theorem U+: for every v, Delta(v) = |N^-(v) \ N^+[v]|? Wait:
    # Let's check exact Thm 2.1+ and Clean-Source Domination Exclusion across multiple peeling orders
    for v in range(n):
        N_v_closed = adj[v] | {v}
        H0_nodes = [x for x in range(n) if x not in N_v_closed]
        for trial in range(num_orders):
            rem = set(H0_nodes)
            Q0 = set()
            R0 = set()
            # greedy peeling
            while True:
                # find non-isolated sources in H[rem]
                non_iso_srcs = []
                for x in rem:
                    if not (in_adj[x] & rem):
                        if adj[x] & rem:
                            non_iso_srcs.append(x)
                if not non_iso_srcs:
                    break
                if trial == 0:
                    q = min(non_iso_srcs)
                elif trial == 1:
                    q = max(non_iso_srcs)
                else:
                    q = random.choice(non_iso_srcs)
                Q0.add(q)
                out_q = adj[q] & rem
                R0 |= out_q
                rem -= ({q} | out_q)
            S_iso = {x for x in rem if not (in_adj[x] & rem)}
            H_prime = rem - S_iso
            # verify S_iso is isolated in H[rem] and clean (no arcs to Q0)
            for s in S_iso:
                assert not (adj[s] & rem), "S_iso not isolated!"
                assert not (adj[s] & Q0), "S_iso not clean!"
            # I_cov(v): vertices in R0? No, wait: what is I_cov(v) in Thm 2.1+?
            # I_cov(v) = vertices in S_iso that are 2-reached by Q0 (i.e., have an in-neighbor in R0)?
            # Wait: let's check both without I_cov and with I_cov!
            # In Thm 2.1+, every s in S_iso with N^-(s) cap R0 != empty is ALREADY 2-reached by Q0!
            # So it does NOT need to be 2-reached by v (actually it's already 2-reached by Q0, wait:
            # in CL repair, I_cov = {s in S_iso : N^-(s) cap R0 != empty} or {s in S_iso : ...}?)
            # Wait: let's compute standard |S_iso| - (d^+(v) + 2 + e + (|R0| - 2|Q0|) + |I_cov|)
            # Wait: if s in S_iso is covered by Q0 (N^-(s) cap R0 != empty), then we DON'T put s in Q,
            # wait: when we do CL repair on {v} u Q0 u Q', v ALREADY 2-reaches everything in S_v,
            # and Q0 ALREADY 2-reaches everything in S_iso with N^-(s) cap R0 != empty!
            # So ONLY S_iso is NOT in H' and contributes to n - |H'|, giving:
            # |{v} u Q0 u Q'| = 1 + |Q0| + |Q'| <= 1 + |Q0| + floor((n - 1 - d^+(v) - |Q0| - |R0| - |S_iso|)/2)
            # For this to be > floor(n/2) = (n-1+e)/2:
            # 2 + 2|Q0| + n - 1 - d^+(v) - |Q0| - |R0| - |S_iso| >= n + 1 + e
            # => |S_iso| <= -d^+(v) + |Q0| - |R0| - e ??? NO!
            # Wait: Q0 u {v} u Q' has |S_iso| in the MINUS sign, so larger |S_iso| makes |Q| SMALLER!
            # Wait: why was Thm 2.1 |S_iso(v)| >= d^+(v) + 2 + (|R0| - 2|Q0|) + e?!
            # Because we DELETE S_iso? NO! In CL repair, we ADD S_iso to Q? NO, we DO NOT delete N^+[v], we do:
            # Q = {v} u Q0 u Q' ONLY works if Q0 u {v} is independent and 2-reaches S_iso.
            # When DOES {v} u Q0 u Q' fail? NEVER! Wait: why does |S_iso| have a LOWER bound in Thm 2.1?!
            # Let's check the sign!
            # If we use Q = {v} u Q0 u Q', then |Q| <= floor((n + 1 - d^+(v) + |Q0| - |R0| - |S_iso|)/2).
            # That's <= floor(n/2) ALWAYS unless d^+(v) + |R0| - |Q0| + |S_iso| <= 0, impossible!
            # NO!! In Thm 2.1, we delete N^-[v] (IN-NEIGHBORS) or N^+[v]?
            # No, we don't put v in Q — we put S_iso in Q? Wait: S_v = Src(D - N^+[v]) is 2-reached by v!
            # Wait: why did Lane 139 Thm 2.1 have |S_iso(v)| >= d^+(v) + 2 + (|R0| - 2|Q0|) + e?!
            # Let's check: 1 + |Q0| + floor((n - 1 - d^+(v) - |Q0| - |R0| - |S_iso|)/2) <= floor(n/2) ALWAYS!
            # Why is {v} u Q0 u Q' NOT a QK of D?!
            # BECAUSE Q' might have arcs to v! Wait: v has no arcs to H', H' MIGHT have arcs to v!
            # If H' has arcs to v, then Q' u {v} might NOT be independent!
            # So in Thm 2.1, we delete N^-[v]?? NO! In G(3,3,4), at a leaf v, d^+(v)=2, |S_iso|=11, |Q0|=1, |R0|=1!
            # Check G(3,3,4): d^+(v)=2, |S_iso|=11, |Q0|=1, |R0|=1 => |S_iso| = 11 vs d^+(v)+2+(|R0|-2|Q0|) = 2+2-1 = 3!
            # WAIT: at a HUB h in G(3,3,4): d^+(h)=7, |S_iso|=12?
            # Let's compute G(3,3,4) right now!
            pass
    return digons, trans_out

def build_G(k, m, L):
    # vertices: for c in 0..k-1: m hubs, then m*L leaves
    stride = m * (1 + L)
    n = k * stride
    adj = [set() for _ in range(n)]
    def hub(c, j): return (c % k) * stride + j
    def leaf(c, j, l): return (c % k) * stride + m + j * L + l
    for c in range(k):
        for j in range(m):
            h = hub(c, j)
            for j2 in range(m):
                adj[h].add(hub(c + 1, j2))
            for l in range(L):
                lf = leaf(c, j, l)
                adj[h].add(lf)
                for j2 in range(m):
                    if j2 != j:
                        adj[lf].add(hub(c, j2))
    return n, adj

n, adj = build_G(3, 3, 4)
in_adj = [set() for _ in range(n)]
for u in range(n):
    for w in adj[u]:
        in_adj[w].add(u)

for name, v in [("hub(0,0)", 0), ("leaf(0,0,0)", 3)]:
    # H0 = D - N^-[v]? No, check D - N^+[v] AND D - N^-[v]
    for mode in ["D - N^+[v]", "D - N^-[v]"]:
        delset = (adj[v] | {v}) if mode == "D - N^+[v]" else (in_adj[v] | {v})
        rem = set(range(n)) - delset
        Q0, R0 = set(), set()
        while True:
            non_iso = [x for x in rem if not (in_adj[x] & rem) and (adj[x] & rem)]
            if not non_iso: break
            q = min(non_iso)
            Q0.add(q)
            out_q = adj[q] & rem
            R0 |= out_q
            rem -= ({q} | out_q)
        S_iso = {x for x in rem if not (in_adj[x] & rem)}
        H_prime = rem - S_iso
        # check N^+(v) <= N^+(S_iso)
        dom = adj[v].issubset(set().union(*(adj[s] for s in S_iso)) if S_iso else set())
        print(f"{name} {mode}: d+={len(adj[v])} d-={len(in_adj[v])} |Q0|={len(Q0)} |R0|={len(R0)} |S_iso|={len(S_iso)} |H'|={len(H_prime)} dom={dom}")
