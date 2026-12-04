#!/usr/bin/env python3
from fractions import Fraction
from itertools import product

def build_digraph(n, arcs):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        if u != v:
            out[u].add(v)
            inn[v].add(u)
    return n, out, inn

def eval_all(name, n, out, inn):
    max_in = max(len(x) for x in inn)
    min_in = min(len(x) for x in inn)
    min_out = min(len(x) for x in out)
    digons = sum(1 for u in range(n) for v in out[u] if u in out[v]) // 2
    best_t1 = -999
    best_lh = -999
    best_arc = -999
    best_is = -999
    m1_list = []
    for w in range(n):
        Nw = {w} | out[w]
        Sw = {s for s in range(n) if s not in Nw and inn[s].issubset(Nw)}
        NpS = set()
        for s in Sw: NpS |= out[s]
        a1 = 0 if w in NpS else 1
        U = Nw | Sw | NpS
        m = len(U) - 2 * (len(Sw) + a1)
        m1_list.append(m)
        if m > best_t1: best_t1 = m
    for u in range(n):
        for v in out[u]:
            NX = {u, v} | out[u] | out[v]
            SX = {s for s in range(n) if s not in NX and inn[s].issubset(NX)}
            NpS = set()
            for s in SX: NpS |= out[s]
            a = 0 if (u in NpS and v in NpS) else 1
            m = len(NX | SX | NpS) - 2 * (len(SX) + a)
            if m > best_arc: best_arc = m
            if len(out[u]) == 1 and m > best_lh: best_lh = m
    print(f"[{name}] n={n} max_in={max_in} min_in={min_in} min_out={min_out} dig={digons} | "
          f"t1={best_t1} lh={best_lh} t2_arc={best_arc} | m1_min={min(m1_list)}")

# Test 1: Asymmetric hub-absorber with 3 leaves per core hub!
# Core: C_k[I_3] -> each core hub h has 3 core out-neighbors (to next layer) + 3 leaves!
# Wait: d^-(core hub) = 3 (from prev layer). Each hub's 3 leaves must go to ABSORBER hubs (d^- <= 4)!
# Suppose each absorber hub a has d^-(a) = 4 (receives 4 leaves from core hubs), and a points to...
# Wait: for absorber a to fail t=1, a needs |S(a)| >= d+(a) + |T(a)|.
# So a points to 2 core hubs (getting their 3+3=6 leaves in S(a)!) -> d+(a) = 2 (no leaves needed on a!).
# WAIT A SECOND! If a points to core hubs, that increases d^-(core hub) above 3 -> at most 1 absorber arc per core hub!
# Let's test!
# Core: C_k[I_3], 3k hubs. Each core hub has 3 core in-arcs (from prev layer) + 1 in-arc from an absorber = 4!
# Wait: if there are A absorbers, each with d^-(a) = 4 (all from core leaves) and d^+(a) = 2 (all to core hubs):
# Total leaves from 3k core hubs = 3k * m.
# Number of absorbers A = 3k * m / 4.
# Total out-arcs from absorbers to core hubs = 2A = 3k * m / 2.
# Core hubs can only accept 1 in-arc each from absorbers (since 3 already used by core) -> 3k * m / 2 <= 3k => m <= 2!
# What if core is C_k[I_2] (2 core in-arcs, leaving 2 in-arc slots per core hub)?
# Then each core hub has 2 core out-neighbors + m leaves.
# Total leaves = 2k * m. Absorbers A = 2k * m / 4 = k*m/2.
# Each absorber has d^+(a) = 2 (to 2 core hubs) -> total out-arcs from absorbers = k*m <= 4k (2 slots per 2k core hubs) => m <= 4!!
# WHOA!! TEST m = 3 and m = 4 on C_k[I_2] + Absorbers RIGHT NOW!!
def build_core_absorber(k, m, abs_dplus=2):
    # Core hubs: 0 .. 2k-1 (layer i has 2i, 2i+1)
    # Leaves of core hub h: 2k + h*m + t (t=0..m-1)
    # Absorbers: A = (2k * m) // 4 (require 2k*m % 4 == 0)
    H = 2 * k
    L = H * m
    assert L % 4 == 0
    A = L // 4
    n = H + L + A
    arcs = []
    # Core C_k[I_2]
    for i in range(k):
        nxt = (i + 1) % k
        for a in range(2):
            for b in range(2):
                arcs.append((2*i+a, 2*nxt+b))
    # Leaves: h -> lf -> absorber
    # Group 4 leaves into each absorber (try both same-hub grouping and spread grouping)
    for idx in range(L):
        h = idx // m
        lf = H + idx
        ab = H + L + (idx // 4)
        arcs.append((h, lf))
        arcs.append((lf, ab))
    # Absorbers -> core hubs (each absorber gets abs_dplus out-arcs to core hubs, respecting d^-(h) <= 4)
    core_extra = [0] * H
    ptr = 0
    for ab_idx in range(A):
        ab = H + L + ab_idx
        for _ in range(abs_dplus):
            # pick next core hub with core_extra < 2
            while core_extra[ptr % H] >= 2:
                ptr += 1
            h = ptr % H
            arcs.append((ab, h))
            core_extra[h] += 1
            ptr += 1
    return build_digraph(n, arcs)

for k in [3, 4, 5, 6]:
    for m in [2, 3, 4]:
        if (2 * k * m) % 4 == 0 and (2 * k * m // 4) * 2 <= 2 * H if False else (2 * k * m // 4) * 2 <= 4 * k:
            eval_all(f"CoreAbs(k={k},m={m},d+a=2)", *build_core_absorber(k, m, 2))

# Now check: what if absorbers point to core hubs in the SAME layer (so absorber's S(ab) gets leaves of both)?
# Wait: in build_core_absorber, core hubs h have d+(h) = 2 + m, and S(h) gets leaves of 2 next-layer hubs = 2m!
# For m=3: d+(h) = 5, |S(h)| = 6, so m1(h) = 5 - 6 - 1 = -2!!
# Wait: what about the LEAVES lf -> ab?!
# S(lf) = S_1(ab) = EMPTY!! Because ab has NO d^- = 1 out-neighbors!!
# AHAHAHA!! THAT'S WHY!! lf -> ab has S(lf) = empty, so margin_1(lf) = 0 >= 0!!
print("\n--- Testing with leaves on absorbers too (2-level) ---")
# For lf -> ab to fail t=1, ab MUST have at least 1 d^-=1 out-neighbor (i.e. ab must have its OWN leaves)!
# If ab has d^-(ab) = 4, and ab has 2 core out-neighbors + 1 leaf -> d+(ab)=3, |S(ab)|=2m=6 -> m1(ab) = 3 - 6 - 1 = -4!
# Where does ab's leaf go? To another core hub (or another absorber)!
def build_2level_abs(k, m, m_abs):
    # Core: C_k[I_2] (H=2k hubs), each has 2 core out + m leaves.
    # Absorbers: A absorbers, each has 4 in-arcs (from core leaves + abs leaves).
    # Wait: total leaves = H*m + A*m_abs. If all go to A absorbers of d^-=4:
    # 4A = H*m + A*m_abs => A*(4 - m_abs) = H*m.
    H = 2 * k
    if (H * m) % (4 - m_abs) != 0:
        return None
    A = (H * m) // (4 - m_abs)
    if 2 * A > 2 * H: # each absorber has 2 out-arcs to core hubs, each core hub has 2 slots
        return None
    L1 = H * m
    L2 = A * m_abs
    n = H + A + L1 + L2
    arcs = []
    for i in range(k):
        nxt = (i + 1) % k
        for a in range(2):
            for b in range(2):
                arcs.append((2*i+a, 2*nxt+b))
    # Core leaves and absorber leaves
    leaf_idx = 0
    ab_in = [0] * A
    ab_ptr = 0
    for h in range(H):
        for t in range(m):
            lf = H + A + leaf_idx
            leaf_idx += 1
            arcs.append((h, lf))
            while ab_in[ab_ptr % A] >= 4:
                ab_ptr += 1
            ab = H + (ab_ptr % A)
            arcs.append((lf, ab))
            ab_in[ab_ptr % A] += 1
            ab_ptr += 1
    for ab_i in range(A):
        ab = H + ab_i
        for t in range(m_abs):
            lf = H + A + leaf_idx
            leaf_idx += 1
            arcs.append((ab, lf))
            # route to a DIFFERENT absorber
            for step in range(1, A + 1):
                cand = (ab_i + step) % A
                if ab_in[cand] < 4:
                    arcs.append((lf, H + cand))
                    ab_in[cand] += 1
                    break
    # Absorbers -> core hubs (2 each)
    core_extra = [0] * H
    ptr = 0
    for ab_i in range(A):
        ab = H + ab_i
        for _ in range(2):
            while core_extra[ptr % H] >= 2:
                ptr += 1
            arcs.append((ab, ptr % H))
            core_extra[ptr % H] += 1
            ptr += 1
    return build_digraph(n, arcs)

for k in [3, 4, 6]:
    for m in [2, 3]:
        for m_abs in [1, 2]:
            G = build_2level_abs(k, m, m_abs)
            if G is not None:
                eval_all(f"2LvlAbs(k={k},m={m},m_abs={m_abs})", *G)
