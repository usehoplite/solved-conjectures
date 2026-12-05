import random
from fractions import Fraction

def in_masks(n, adj):
    inm = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            inm[v] |= (1 << u)
            m ^= lsb
    return inm

# Check if ANY b_cnt=3 (one-way C3) with k_cnt=3..6 and EVERY b_i having an in-neighbor in K_P can fail t < 1/2!
# Specifically try asymmetric patterns: e.g. b0 has 1 in-neighbor, b1 has 2, b2 has 3; or S_0, S_1, S_2 disjoint cliques!
from probe_t22_deep import solve_bp_lp

random.seed(555)
fails = 0
min_t = 1.0
best = None
for trial in range(20000):
    k_cnt = random.randint(3, 6)
    nP = 3 + k_cnt
    adjP = [0] * nP
    adjP[0] |= 1 << 1
    adjP[1] |= 1 << 2
    adjP[2] |= 1 << 0
    # Each k in 3..nP-1 chooses a random subset of {0,1,2} to point TO (and receives arcs from the rest)
    # Bias heavily toward pointing to 0 or 1 vertex of {0,1,2}!
    for k in range(3, nP):
        r = random.random()
        if r < 0.25:
            # point to none (all b -> k)
            for b in range(3): adjP[b] |= 1 << k
        elif r < 0.85:
            # point to 1 vertex of {0,1,2}
            t_b = random.randint(0, 2)
            for b in range(3):
                if b == t_b: adjP[k] |= 1 << b
                else: adjP[b] |= 1 << k
        else:
            # point to 2 vertices
            skip = random.randint(0, 2)
            for b in range(3):
                if b == skip: adjP[b] |= 1 << k
                else: adjP[k] |= 1 << b
    inm = in_masks(nP, adjP)
    kp_mask = ((1 << nP) - 1) ^ 7
    if any((inm[b] & kp_mask) == 0 for b in range(3)):
        continue
    # K_P: random alpha<=2 (or tournament)
    for a in range(3, nP):
        for b in range(a + 1, nP):
            if random.random() < 0.5: adjP[a] |= 1 << b
            else: adjP[b] |= 1 << a
    t, dual = solve_bp_lp(nP, 3, adjP)
    if t < min_t:
        min_t = t
        best = (nP, adjP, t, dual)
    if t < 0.5 - 1e-7:
        fails += 1

print(f"[STRESS b_cnt=3] 20000 trials: fails={fails}, min_t={min_t:.6f}")
if best and best[2] < 0.5 - 1e-7:
    print(f"  WITNESS: nP={best[0]}, t={best[2]:.6f}, dual={[round(x,4) for x in best[3]]}, adjP={best[1]}")

# Exhaustive n=4 with STRICT source-free GID (matching Lane 189!)
from probe_t22_and_t3 import is_sc, has_gnid, has_thm_c, has_thm_c_swap, peel_sets
from probe_t22_and_t3_v2 import has_thm_c_swap_w, has_thm_c_digon_w

def has_gid_sf(n, adj):
    inm = in_masks(n, adj)
    for z in range(n):
        for u in range(n):
            if z != u and ((adj[z] >> u) & 1) and (inm[z] & ~inm[u]) == 0:
                # check D - u is source-free: no x != u has inm[x] == (1 << u)
                ok = True
                for x in range(n):
                    if x != u and inm[x] == (1 << u):
                        ok = False
                        break
                if ok:
                    return True
    return False

def has_gnid_sf(n, adj):
    inm = in_masks(n, adj)
    und = [adj[u] | inm[u] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and not ((und[u] >> v) & 1):
                if (inm[u] & ~inm[v]) == 0 and (und[v] & ~und[u]) == 0:
                    # GNID deletes v (wait: check D-v is source-free!)
                    ok = True
                    for x in range(n):
                        if x != v and inm[x] == (1 << v):
                            ok = False
                            break
                    if ok:
                        return True
    return False

def has_uss_nonindep(n, adj):
    Uss = []
    for u in range(n):
        Hu, Ru, S0, N_S0, Hp, S1, N_S1 = peel_sets(n, adj, u)
        if (Ru & ~(N_S0 & N_S1)) == 0:
            Uss.append(u)
    for i in range(len(Uss)):
        for j in range(i + 1, len(Uss)):
            a, b = Uss[i], Uss[j]
            if ((adj[a] >> b) & 1) or ((adj[b] >> a) & 1):
                return True
    return False

n = 4
arcs = [(i, j) for i in range(n) for j in range(n) if i != j]
sc_cnt = 0
esc_l189 = 0
esc_cswap = 0
esc_new = 0
esc_new_examples = []
for mask in range(1 << len(arcs)):
    adj = [0] * n
    for bit, (u, v) in enumerate(arcs):
        if (mask >> bit) & 1:
            adj[u] |= 1 << v
    if not is_sc(n, adj):
        continue
    sc_cnt += 1
    if has_gid_sf(n, adj) or has_gnid_sf(n, adj) or has_thm_c(n, adj) or has_uss_nonindep(n, adj):
        continue
    esc_l189 += 1
    if not has_thm_c_swap(n, adj):
        esc_cswap += 1
    if not (has_thm_c_swap_w(n, adj) or has_thm_c_digon_w(n, adj)):
        esc_new += 1
        if len(esc_new_examples) < 5:
            esc_new_examples.append(adj)

print(f"\n[EXHAUSTIVE n=4 STRICT SF GID/GNID] sc={sc_cnt}:")
print(f"  Escapers of {{GID_sf, GNID_sf, C, U**}}:                {esc_l189}")
print(f"  Escapers of {{GID_sf, GNID_sf, C, C-Swap, U**}}:        {esc_cswap}")
print(f"  Escapers of {{GID_sf, GNID_sf, C, C-Swap-W, C-DigonW, U**}}: {esc_new}")
for ex in esc_new_examples:
    print("   remaining n=4 escaper:", ex)
