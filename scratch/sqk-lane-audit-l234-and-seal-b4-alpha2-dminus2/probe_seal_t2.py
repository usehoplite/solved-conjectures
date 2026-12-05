import random
from fractions import Fraction

def n_plus_closed(adj, S):
    res = set(S)
    for u in S:
        res |= adj[u]
    return res

def n_plus2_closed(adj, S):
    n1 = n_plus_closed(adj, S)
    res = set(n1)
    for u in n1:
        res |= adj[u]
    return res

def has_alpha_le_2(n, adj):
    for u in range(n):
        for v in range(u + 1, n):
            if v in adj[u] or u in adj[v]:
                continue
            for w in range(v + 1, n):
                if w not in adj[u] and u not in adj[w] and w not in adj[v] and v not in adj[w]:
                    return False
    return True

def all_qks(n, adj):
    V = set(range(n))
    qks = []
    for u in range(n):
        if n_plus2_closed(adj, {u}) == V:
            qks.append(frozenset([u]))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                if n_plus2_closed(adj, {u, v}) == V:
                    qks.append(frozenset([u, v]))
    return qks

# Construct the 9-vertex hostile witness from Lane 234's description:
# B = {0,1,2,3}, z0 = 4, y = z1 = 5, R_y = {6,7,8} (a C3 tournament)
# 0 -> R_y, 3 -> ... let's build an extreme hostile family explicitly!
def build_extreme_hostile(rng):
    # B = {0,1,2,3}, z0 = 4, z1 = 5 (or z0=z1=4), R0 = {6,7,8} (C3: 6->7->8->6)
    # Try to minimize coverage of B U R0 by z0-avoiding QKs!
    # Make z1 = 5 NOT beat R0 (so R0 -> 5 or non-adj to 5)
    # Wait: if R0 -> 5, then 5 blocks I1={1,3} => neither 1 nor 3 points to R0!
    # And 4 blocks I0={0,2} => neither 0 nor 2 points to R0!
    # WAIT A SECOND! If r in R0 has r -> z0 AND r -> z1, then NO b in B points to r!
    # So every r in R0 has Q*_r covering ALL OF B!!
    # Therefore, to make R0 NOT cover B, we must have r NOT -> z1!
    # Since we also want z1 NOT -> r (so R0 not in N^+[z1]), r and z1 must be NON-ADJACENT!
    # AHA!! If r in R0 is NON-ADJACENT to z1, then {z1, r} IS AN INDEPENDENT QK AVOIDING z0!!
    # WHOA!! STOP AND CHECK THIS!!
    pass

# Let's test this insight immediately!
print("Testing the alpha<=2 non-edge coupling between y and R0 U S0...")

# Wait: suppose v in (R0 U S0) \ N^+[y]!
# There are ONLY TWO possibilities for the relation between v and y:
# Case A: v is NON-ADJACENT to y!
#   Then {y, v} is an INDEPENDENT QK avoiding z0!
#   Wait: does {y, v} cover all of B? Not necessarily if y misses some b in B.
# Case B: v -> y (and y -/-> v)!
#   WAIT A SECOND!!
#   If y = z1 (blocking I1 = {1, 3}), and v -> y, then NO vertex of I1 = {1, 3} points to v!!
#   AND if v in R0 (so v -> z0, blocking I0 = {0, 2}), then NO vertex of I0 = {0, 2} points to v!!
#   SO IF v in R0 AND v -> z1, THEN NO VERTEX OF B POINTS TO v!!
#   HENCE v ITSELF HAS AN AUGMENTED QK Q*_v IN {{v}, {v, b}} THAT 1-COVERS ALL OF B!!

# Let's check ALL cases of v in (R0 U S0) \ N^+[y] in Python on 300 adversarial graphs!
def build_adversarial_remaining(n, rng, z0_eq_z1=False):
    for _ in range(300):
        adj = {i: set() for i in range(n)}
        adj[0].add(1); adj[1].add(2); adj[2].add(3); adj[3].add(0)
        z0 = 4
        # Give z0 out-arcs to B: minimum possible (2 consecutive or 2 opposite? Must hit {0,2} and {1,3})
        b_hit = [rng.choice([0, 2]), rng.choice([1, 3])]
        for b in b_hit: adj[z0].add(b)
        if rng.random() < 0.3: adj[z0].add(rng.choice([0,1,2,3]))
        if z0_eq_z1:
            start_rest = 5
        else:
            z1 = 5
            b_hit1 = [rng.choice([0, 2]), rng.choice([1, 3])]
            for b in b_hit1: adj[z1].add(b)
            if rng.random() < 0.3: adj[z1].add(rng.choice([0,1,2,3]))
            r = rng.random()
            if r < 0.4: adj[z0].add(z1)
            elif r < 0.8: adj[z1].add(z0)
            start_rest = 6

        # Make MOST of K \ {z0} be in R0 or S0, and try to avoid y -> R0 U S0
        for u in range(start_rest, n):
            role = rng.choices(["R0", "S0", "AK"], weights=[0.5, 0.35, 0.15])[0]
            if role == "R0":
                adj[u].add(z0)
                for b in [0, 2]:
                    if rng.random() < 0.55: adj[u].add(b)
                if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0, 2]))
                if z0_eq_z1:
                    for b in [1, 3]:
                        if rng.random() < 0.55: adj[u].add(b)
                    if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1, 3]))
                else:
                    for b in [1, 3]:
                        c = rng.random()
                        if c < 0.3: adj[u].add(b)
                        elif c < 0.85: adj[b].add(u)
            elif role == "S0":
                for b in [0, 1, 2, 3]:
                    c = rng.random()
                    if c < 0.4: adj[u].add(b)
                    elif c < 0.9: adj[b].add(u)
            else:
                adj[z0].add(u)
                for b in [0, 1, 2, 3]:
                    c = rng.random()
                    if c < 0.4: adj[u].add(b)
                    elif c < 0.85: adj[b].add(u)

        K_rest = list(range(5, n))
        for i in range(len(K_rest)):
            for j in range(i + 1, len(K_rest)):
                u, v = K_rest[i], K_rest[j]
                # Bias away from z1 -> u
                if not z0_eq_z1 and u == 5:
                    c = rng.random()
                    if c < 0.15: adj[u].add(v)
                    elif c < 0.55: adj[v].add(u)
                    # else non-edge (0.45)
                else:
                    c = rng.random()
                    if c < 0.42: adj[u].add(v)
                    elif c < 0.84: adj[v].add(u)
                    elif c < 0.90: adj[u].add(v); adj[v].add(u)

        if not z0_eq_z1:
            for u in K_rest:
                if u != 5 and 5 in adj[u]:
                    adj[1].discard(u); adj[3].discard(u)
                    if 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1, 3]))
        for u in K_rest:
            if z0 in adj[u]:
                adj[0].discard(u); adj[2].discard(u)
                if z0_eq_z1: adj[1].discard(u); adj[3].discard(u)
                if 0 not in adj[u] and 2 not in adj[u]: adj[u].add(rng.choice([0, 2]))
                if z0_eq_z1 and 1 not in adj[u] and 3 not in adj[u]: adj[u].add(rng.choice([1, 3]))

        V = set(range(n))
        if any(not any(v in adj[u] for u in range(n)) for v in range(n)): continue
        if not has_alpha_le_2(n, adj): continue
        kings = {u for u in range(n) if n_plus2_closed(adj, {u}) == V}
        if kings != set(range(4, n)): continue
        if z0 in n_plus2_closed(adj, {0, 2}): continue
        if z0_eq_z1:
            if z0 in n_plus2_closed(adj, {1, 3}): continue
        else:
            if 5 in n_plus2_closed(adj, {1, 3}): continue
        return adj
    return None

# Test: does a PURE z0-avoiding distribution (or 2-QK mix with Pr[z0]<=1/2) ALWAYS work?
# Wait: let's test the SPECIFIC candidate family:
# C_small = { Q*_y } U { Q_K from Thm 3.4 on K\{z0} } U { Q*_z0 } U { {z0, s} : s in S0 }
# AND ALSO test ALL z0-avoiding QKs vs 50/50 mix of (Q*_z0, Q*_y, {z0, s}, Q_K)!
rng = random.Random(123)
found = 0
min_small_mix = 1.0
min_all_av = 1.0
for trial in range(400):
    n = rng.choice([7, 8, 9, 10])
    z0_eq_z1 = (trial % 3 == 0)
    adj = build_adversarial_remaining(n, rng, z0_eq_z1=z0_eq_z1)
    if adj is None: continue
    found += 1
    V = set(range(n))
    z0 = 4
    B = {0, 1, 2, 3}
    K = V - B
    qks = all_qks(n, adj)
    qks_av = [Q for Q in qks if z0 not in Q]
    qks_hit = [Q for Q in qks if z0 in Q]

    # Build the SMALL closed-form family:
    # 1. Q*_y (any z0-avoiding QK covering all of B)
    qks_av_B = [Q for Q in qks_av if B <= n_plus_closed(adj, Q)]
    assert len(qks_av_B) >= 1, "Thm 3.5 violated!"
    # 2. Q_K subseteq K \ {z0}
    qks_K_av = [Q for Q in qks_av if Q <= (K - {z0})]
    # 3. Q_hit = {Q in qks_hit}
    # Run MWU to minimize max over SMALL family:
    # Allowed M-safe distributions: pure Q in qks_av_B U qks_K_av, OR 50/50 of (Q_hit, Q_av)
    P = sorted(V - {z0})
    w = {v: 1.0 for v in P}
    for it in range(150):
        tot = sum(w.values())
        best_av_all = max(sum(w[v] for v in n_plus_closed(adj, Q) if v in w) / tot for Q in qks_av)
        best_av_small = max(sum(w[v] for v in n_plus_closed(adj, Q) if v in w) / tot for Q in (qks_av_B + qks_K_av))
        best_hit = max(sum(w[v] for v in n_plus_closed(adj, Q) if v in w) / tot for Q in qks_hit)
        val_small = max(best_av_small, 0.5 * (best_av_small + best_hit))
        if best_av_all < min_all_av: min_all_av = best_av_all
        if val_small < min_small_mix: min_small_mix = val_small
        # update
        Q1 = max(qks_av_B + qks_K_av, key=lambda Q: sum(w[v] for v in n_plus_closed(adj, Q) if v in w))
        Q2 = max(qks_hit, key=lambda Q: sum(w[v] for v in n_plus_closed(adj, Q) if v in w))
        c1 = n_plus_closed(adj, Q1)
        c2 = n_plus_closed(adj, Q2)
        for v in P:
            c = 0.5 * ((1 if v in c1 else 0) + (1 if v in c2 else 0))
            w[v] *= (0.85 ** c)

print(f"Found {found} adversarial graphs: min_all_av={min_all_av:.4f}, min_small_mix={min_small_mix:.4f}")
