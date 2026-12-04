from fractions import Fraction
from exact_lp import solve_max_min_game, build_blowup

adj_t10 = [240, 117, 897, 567, 196, 148, 556, 330, 123, 435]
sizes32 = [1, 1, 5, 5, 1, 1, 5, 5, 3, 5]
nU, adjU, grp = build_blowup(10, adj_t10, sizes32)

# Compute w_opt on T32
reach = set()
for u in range(nU):
    in_u = [v for v in range(nU) if (adjU[v] >> u) & 1]
    in_u_mask = sum(1 << v for v in in_u)
    for x in in_u:
        n1 = ((1 << x) | adjU[x]) & in_u_mask
        n2 = n1
        m = n1
        while m:
            lsb = m & -m
            y = lsb.bit_length() - 1
            n2 |= (adjU[y] & in_u_mask)
            m ^= lsb
        if n2 == in_u_mask:
            reach.add(x)
reach_list = sorted(reach)
A = [[Fraction(1) if (v == x or ((adjU[x] >> v) & 1)) else Fraction(0) for v in range(nU)] for x in reach_list]
val_cov, _, w_opt = solve_max_min_game(A)
supp = [v for v in range(nU) if w_opt[v] > 0]
z = 12
B1 = [2, 3, 4, 5, 6]
B2 = [19, 20, 21, 22, 23]

print(f"T32: w_opt(B1) = {sum(w_opt[u] for u in B1)} ({float(sum(w_opt[u] for u in B1)):.5f})")
print(f"T32: w_opt(B2) = {sum(w_opt[u] for u in B2)} ({float(sum(w_opt[u] for u in B2)):.5f})")
print(f"T32: w_opt[0]={w_opt[0]}, w_opt[1]={w_opt[1]}, w_opt[12]={w_opt[12]}")

# Check if any u in B2 has an arc to 0, or any u in B1 has an arc to 1
print("B2 -> 0:", [u for u in B2 if (adjU[u] >> 0) & 1])
print("B1 -> 1:", [u for u in B1 if (adjU[u] >> 1) & 1])

# Wait! Check what happens if we pick a Q' in D - N^+[v] for v in U U Q0
# In D_back: U = {0..31}, Q0 = {q_v : v in supp}.
# Arcs: U is T32; v -> q_v; and for q_y in Q0: q_y -> B1 (if y not in B1) else q_y -> B2.
# For ANY QK Q' of H = D - N^+[v]:
#   Case A: Q' cap U is empty (pure-Q0 QK of H).
#     Can Q' subseteq Q0 2-dominate H?
#     Every q_y only has out-neighbors in B1 or B2!
#     So N^+_H(Q') cap U subseteq B1 U B2, and N^{++}_H(Q') cap U subseteq N^+_U[B1 U B2].
#     Let's check if N^+_U[B1 U B2] covers all of U \ N^+_U[v]!
B12_mask = sum(1 << u for u in B1 + B2)
cov_B12 = B12_mask
for u in B1 + B2:
    cov_B12 |= adjU[u]
uncov_B12 = [u for u in range(nU) if not ((cov_B12 >> u) & 1)]
print(f"Vertices of U NOT 1-dominated by B1 U B2: {uncov_B12}")

# Check: if Q' has q_y in Q' (for some y not in B1), then q_y 1-dominates B1 and 2-dominates {q_b : b in B1}
# AND 2-dominates N^+_U(B1).
# Wait: if Q' ALSO has x in U (at most 1 vertex since U is a tournament!), then x MUST NOT be in B1 (if q_y -> B1)
# and x MUST NOT have x -> q_y (i.e. x != y).
# Let's compute the EXACT minimum weight w(L_v(Q') cap Q0) over ALL v in U U Q0 and ALL Q' in Q(D - N^+[v])!
# Note: Q' cap U has size 0 or 1!
# For a fixed v and fixed x in (U \ N^+[v]) U {None}:
#   Which q_y in Q0 \ N^+[v] are ALLOWED in Q' (independent of x)?
#   - If x is None: all q_y in Q0 \ N^+[v] are allowed.
#   - If x is in U: q_y is forbidden iff y == x (arc x -> q_y) OR x in N^+(q_y) (arc q_y -> x)!
#   Once we decide whether Q' includes at least one q_y with q_y -> B1 (flag f1) and/or at least one q_y with q_y -> B2 (flag f2):
#   The set of vertices in U 2-dominated by {x} U Q' is COMPLETELY DETERMINED by (x, f1, f2)!
#   And for each q_w in Q0 \ N^+[v], q_w is 2-dominated by {x} U Q' iff:
#     w in N^+_U[x]  OR  (f1 and w in B1)  OR  (f2 and w in B2)!
#   (Because in-neighbors of q_w are ONLY {w}, so q_w is 2-dominated iff w is 1-dominated!)
#   SO WE CAN COMPUTE THE EXACT MINIMUM WEIGHT OVER ALL 2^30 SUBSETS IN MILLISECONDS BY TRYING ALL 4 (f1, f2) FLAGS!!

def exact_min_cl_any_v(back_map):
    """
    back_map[y] = list of u in U that q_y points to (must not contain y).
    Returns exact min weight over all v in U U Q0 and all Q' in Q(D - N^+[v]).
    """
    # Group Q0 vertices by their distinct back-arc target sets
    target_sets = sorted(set(tuple(sorted(back_map[y])) for y in supp))
    k_types = len(target_sets)
    type_of = {y: target_sets.index(tuple(sorted(back_map[y]))) for y in supp}
    type_mask = [sum(1 << u for u in ts) for ts in target_sets]

    best_w = Fraction(2)
    best_info = None
    all_U = (1 << nU) - 1

    # Pivot over v in U and v in Q0
    pivots = [('U', u) for u in range(nU)] + [('Q', y) for y in supp]
    for pkind, pv in pivots:
        if pkind == 'U':
            del_U = (1 << pv) | adjU[pv]
            del_Q = {pv} if pv in supp else set()
        else:
            del_U = sum(1 << u for u in back_map[pv])
            del_Q = {pv}
        rem_U = all_U & ~del_U
        rem_Q = [y for y in supp if y not in del_Q]

        # Try x = None and each x in rem_U
        x_cands = [None] + [u for u in range(nU) if (rem_U >> u) & 1]
        for x in x_cands:
            # Try all subsets of active types (2^k_types, here k_types=2 -> 4!)
            for tmask in range(1 << k_types):
                # Check if we can pick at least one allowed q_y for each active type
                # Allowed q_y in rem_Q: if x is not None, y != x and not ((type_mask[type_of[y]] >> x) & 1)
                allowed_by_type = [[] for _ in range(k_types)]
                for y in rem_Q:
                    t = type_of[y]
                    if not ((tmask >> t) & 1):
                        continue
                    if x is not None and (y == x or ((type_mask[t] >> x) & 1)):
                        continue
                    allowed_by_type[t].append(y)
                if any(((tmask >> t) & 1) and not allowed_by_type[t] for t in range(k_types)):
                    continue

                # Compute 1-dominated vertices in rem_U by {x} U (active types)
                n1_U = 0
                if x is not None:
                    n1_U |= ((1 << x) | adjU[x]) & rem_U
                for t in range(k_types):
                    if (tmask >> t) & 1:
                        n1_U |= (type_mask[t] & rem_U)
                # Compute 2-dominated vertices in rem_U
                n2_U = n1_U
                m = n1_U
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    n2_U |= (adjU[u] & rem_U)
                    m ^= lsb
                if n2_U != rem_U:
                    continue

                # Which q_w in rem_Q are NOT 2-dominated? (i.e. w not in n1_U)
                # Those MUST be in Q'!
                forced_Q = [w for w in rem_Q if not ((n1_U >> w) & 1)]
                # Check if any forced q_w conflicts with x or has an inactive type!
                ok = True
                for w in forced_Q:
                    if x is not None and (w == x or ((type_mask[type_of[w]] >> x) & 1)):
                        ok = False
                        break
                    if not ((tmask >> type_of[w]) & 1):
                        # Wait: if w is forced into Q', its type MUST be active!
                        ok = False
                        break
                if not ok:
                    continue

                # Now minimize weight of Q' cap Q0: must include forced_Q, plus at least 1 allowed q_y per active type not yet covered by forced_Q
                chosen_Q = set(forced_Q)
                for t in range(k_types):
                    if (tmask >> t) & 1:
                        if not any(type_of[w] == t for w in chosen_Q):
                            # Pick min-weight allowed q_y of type t
                            best_y = min(allowed_by_type[t], key=lambda y: w_opt[y])
                            chosen_Q.add(best_y)

                # Now apply CL lift L_{pv}(Q')!
                # Does pv get added?
                if pkind == 'U':
                    # pv is blocked iff (x is not None and x -> pv) OR (some q_y in chosen_Q has q_y -> pv)
                    # Note: pv is in U, so adding pv does NOT change w(Q cap Q0)!
                    final_Q = chosen_Q
                else:
                    # pv is q_{pv} in Q0. Blocked iff pv == x!
                    if x == pv:
                        final_Q = chosen_Q
                    else:
                        final_Q = chosen_Q | {pv}
                tot_w = sum(w_opt[w] for w in final_Q)
                if tot_w < best_w:
                    best_w = tot_w
                    best_info = (pkind, pv, x, tmask, len(final_Q))
    return best_w, best_info

back_map_1 = {y: (B2 if y in B1 else B1) for y in supp}
bw, binfo = exact_min_cl_any_v(back_map_1)
print(f"\nD_CL_Any_V (back-arcs to B1/B2) EXACT min CL-Any-V weight = {bw} ({float(bw):.6f})  info={binfo}")
print(f"   > 1/2?! {bw > Fraction(1, 2)}")
