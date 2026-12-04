from itertools import combinations

def build_gsparse_t7(m):
    # Hubs 0..6: circulant tournament C_7(1,2,3) -> i beats i+1, i+2, i+3 (mod 7)
    # Root r = 0.
    # D - {0} has hubs {1,2,3} (transitive: 1->2->3, 1->3) and {4,5,6} (transitive: 4->5->6, 4->6).
    # For each hub i in 0..6, add m leaves L_i: hub i -> every leaf in L_i.
    # To keep D - {0} 2-acyclic (A1 = {1,2,3} U L_0 U L_1 U L_2 U L_3? No, put L_i in A1 or A2 so NO cycle in A1 or A2):
    # Put L_i (for i in {1,2,3}) in A2? No: if L_i in A1, then i -> L_i is in A1, so if L_i only has out-arcs to A2 (or 0), A1 stays acyclic!
    # Put L_i (for i in {4,5,6}) in A2, with out-arcs only to A1 (or 0), so A2 stays acyclic!
    # Put L_0 in A1, with out-arcs only to A2 (or 0)!
    # Also we want leaves in L_i to become ISOLATED in R_I when hub i is beaten by I!
    # A leaf u in L_i becomes isolated in R_I iff its in-neighbor (i) is in N^+[I] AND all its out-neighbors are in N^+[I]!
    # So give each leaf u in L_i a SINGLE out-neighbor: i+1 (or for i=3 -> 4, for i=6 -> 0, for i=0 -> 1? Wait: if i=1 -> 2, both 1,2 in A1, 1->L_1->2 is STILL ACYCLIC because 1 < 2!!).
    # YES!! In A1 = {1,2,3}: 1 -> L_1 -> 2, 2 -> L_2 -> 3, 3 -> L_3 -> 4 (4 in A2!),
    # In A2 = {4,5,6}: 4 -> L_4 -> 5, 5 -> L_5 -> 6, 6 -> L_6 -> 0 (root!),
    # And for L_0: 0 -> L_0 -> 1 (in A1; L_0 in A2 so L_0 -> 1 goes A2 -> A1!).
    # Check acyclicity of A1 = {1,2,3} U L_1 U L_2 U L_3: topo order 1 < L_1 < 2 < L_2 < 3 < L_3! 100% ACYCLIC!
    # Check acyclicity of A2 = {4,5,6} U L_4 U L_5 U L_6 U L_0: topo order L_0 < 4 < L_4 < 5 < L_5 < 6 < L_6! 100% ACYCLIC!
    n = 7 + 7 * m
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    def add(u, v):
        out[u].add(v)
        inn[v].add(u)
    for i in range(7):
        for d in (1, 2, 3):
            add(i, (i + d) % 7)
    for i in range(7):
        nxt = (i + 1) % 7
        for k in range(m):
            leaf = 7 + i * m + k
            add(i, leaf)
            add(leaf, nxt)
    return n, out, inn

def safe_s0_bound(n, out, inn, I):
    I_set = set(I)
    NpI = set(I_set)
    for u in I_set:
        NpI |= out[u]
    R = set(range(n)) - NpI
    # Sources of R
    S0 = set()
    Sp = set()
    for x in R:
        if not (inn[x] & R):
            if not (out[x] & R):
                S0.add(x)
            else:
                Sp.add(x)
    # Fixed point of S0_safe:
    # Start with S0_safe = S0 (optimistic? No: start with S0_rem = empty, or start with S0_safe = empty and grow!)
    # Let's compute exact greatest fixed point of S0_safe:
    # Given current S0_safe, the active residual that Q_R lives in is R_act = R - S0_safe.
    # A vertex u in I is safe iff inn[u] & R_act == empty (no vertex in R_act can evict u!).
    # Then s in S0 is safe iff s is 2-dominated by I_safe (exists u in I_safe, y in out[u], s in out[y]).
    # Wait: iterate from S0_safe = S0 shrinking until fixed point (greatest fixed point, valid because if Q_R <= R \ S0_safe, then I_safe is NEVER evicted by Q_R!).
    S0_safe = set(S0)
    while True:
        R_act = R - S0_safe
        I_safe = {u for u in I_set if not (inn[u] & R_act)}
        reach2_Isafe = set()
        for u in I_safe:
            for y in out[u]:
                reach2_Isafe |= out[y]
        new_safe = {s for s in S0_safe if s in reach2_Isafe}
        if new_safe == S0_safe:
            break
        S0_safe = new_safe
    S0_rem = S0 - S0_safe
    # Exact bound: floor((n + |I| - |N^+(I)| + |S0_rem| - |S0_safe|) / 2)
    # Note |N^+(I)| = |NpI| - |I|
    num = n + len(I_set) - (len(NpI) - len(I_set)) + len(S0_rem) - len(S0_safe)
    return num // 2, num - n, len(S0_safe), len(S0_rem)

for m in [2, 3, 4, 5, 6]:
    n, out, inn = build_gsparse_t7(m)
    r = 0
    Nm_r = {r} | inn[r]
    half = n // 2
    best1 = (10**9, None)
    best2 = (10**9, None)
    for w in Nm_r:
        b, delta, ss, sr = safe_s0_bound(n, out, inn, [w])
        if b < best1[0]:
            best1 = (b, (w, delta, ss, sr))
        for x in range(n):
            if x == w or x in out[w] or x in inn[w]:
                continue
            b2, d2, ss2, sr2 = safe_s0_bound(n, out, inn, [w, x])
            if b2 < best2[0]:
                best2 = (b2, ((w, x), d2, ss2, sr2))
    print(f"T7 m={m} (n={n}, floor(n/2)={half}): best1={best1[0]} {best1[1]} | best2={best2[0]} {best2[1]}")
