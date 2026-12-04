import random
from fractions import Fraction
from exact_alpha2_fh_test import (
    Nplus_closed, Npp_closed, all_qks_alpha2, get_blockers,
    simplex_max, check_thm5_extension
)
from test_4col_f12_and_0of4 import build_f12_qks, has_dh

def check_fh_lp(n, adj, qks):
    cov_map = {Q: Nplus_closed(adj, Q) for Q in qks}
    opts = {}
    var_idx = {}
    nvars = 0
    for v in range(n):
        seen = {}
        for Q in qks:
            C = cov_map[Q]
            if v in C and C not in seen:
                seen[C] = Q
        opts[v] = list(seen.items())
        if not opts[v]:
            return Fraction(0)
        for i in range(len(opts[v])):
            var_idx[(v, i)] = nvars
            nvars += 1
    t_idx = nvars
    nvars += 1
    A, b = [], []
    for v in range(n):
        r1 = [0]*nvars; r2 = [0]*nvars
        for i in range(len(opts[v])):
            r1[var_idx[(v, i)]] = 1
            r2[var_idx[(v, i)]] = -1
        A.append(r1); b.append(1)
        A.append(r2); b.append(-1)
    for u in range(n):
        for v in range(u + 1, n):
            row = [0]*nvars
            row[t_idx] = 1
            for i, (C, Q) in enumerate(opts[u]):
                if v in C:
                    row[var_idx[(u, i)]] = -1
            for j, (C, Q) in enumerate(opts[v]):
                if u in C:
                    row[var_idx[(v, j)]] = -1
            A.append(row); b.append(0)
    c = [0]*nvars
    c[t_idx] = 1
    val, _ = simplex_max(A, b, c)
    return val if val is not None else Fraction(0)

def test_f12_fh_4col():
    print("=== TEST 1: 4-Colorable F12 FH on instances where F12 DH failed ===")
    rng = random.Random(20261204)
    n = 8
    C = [{i for i in range(n) if i % 4 == c} for c in range(4)]
    dh_fails = 0
    fh_fails = 0
    min_fh = Fraction(10)
    for trial in range(400):
        density = rng.choice([0.3, 0.5, 0.7, 0.9])
        digons = (trial % 4 == 0)
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if u % 4 == v % 4: continue
                r = rng.random()
                if not digons:
                    if r < density / 2: adj[u].add(v)
                    elif r < density: adj[v].add(u)
                else:
                    if r < density * 0.4: adj[u].add(v)
                    elif r < density * 0.8: adj[v].add(u)
                    elif r < density: adj[u].add(v); adj[v].add(u)
        for v in range(n):
            if not any(v in adj[u] for u in range(n)):
                adj[(v + 1) % n].add(v)
        f12 = build_f12_qks(n, adj, C)
        if not has_dh(n, adj, f12):
            dh_fails += 1
            val = check_fh_lp(n, adj, f12)
            min_fh = min(min_fh, val)
            if val < 1:
                fh_fails += 1
    print(f"n=8 (400 trials): F12_DH_fails={dh_fails}, F12_FH_fails={fh_fails}, min_F12_FH={min_fh}")

def is_alpha_le_2(n, adj):
    for u in range(n):
        for v in range(u + 1, n):
            if v in adj[u] or u in adj[v]: continue
            for w in range(v + 1, n):
                if w not in adj[u] and u not in adj[w] and w not in adj[v] and v not in adj[w]:
                    return False
    return True

def test_thm5_ext_general_alpha2():
    print("\n=== TEST 2: Theorem 5 Extension on General Blocked alpha(D)<=2 (incl. C_5-complement / non-cobip) ===")
    # Build C_5-complement blowup (non-co-bipartite alpha=2!) and random general alpha<=2 digraphs
    # C_5 complement is C_5 itself! Wait: alpha(C_5) = 2 and C_5 is NOT co-bipartite (chi(bar(C_5)) = chi(C_5) = 3)!
    # Take blowups of C_5 (with each blob a tournament, so alpha(D) = 2 and NOT co-bipartite!)
    rng = random.Random(12345)
    tested = 0
    fails = 0
    min_val = Fraction(10)
    for blob_sizes in [(1,1,1,1,1), (2,2,1,1,1), (2,2,2,1,1), (2,2,2,2,1), (2,2,2,2,2)]:
        n = sum(blob_sizes)
        blobs = []
        cur = 0
        for s in blob_sizes:
            blobs.append(list(range(cur, cur + s)))
            cur += s
        # Non-edges ONLY between consecutive blobs i and (i+1)%5 (so complement is a blowup of C_5 => alpha=2, non-cobip!)
        for trial in range(40):
            adj = [set() for _ in range(n)]
            for i in range(5):
                # Semicomplete inside blob i
                for a in range(len(blobs[i])):
                    for b in range(a + 1, len(blobs[i])):
                        u, v = blobs[i][a], blobs[i][b]
                        if rng.random() < 0.5: adj[u].add(v)
                        else: adj[v].add(u)
                # Between blob i and blob (i+2)%5: ALWAYS adjacent (since in C_5 complement, i and i+2 are adjacent!)
                j = (i + 2) % 5
                for u in blobs[i]:
                    for v in blobs[j]:
                        if rng.random() < 0.5: adj[u].add(v)
                        else: adj[v].add(u)
                # Between blob i and blob (i+1)%5: some non-edges allowed
                j2 = (i + 1) % 5
                for u in blobs[i]:
                    for v in blobs[j2]:
                        r = rng.random()
                        if r < 0.25: adj[u].add(v)
                        elif r < 0.50: adj[v].add(u)
            if not all(any(v in adj[u] for u in range(n)) for v in range(n)):
                continue
            bl = get_blockers(n, adj)
            if not any(bl.values()):
                continue
            qks = all_qks_alpha2(n, adj)
            if not qks: continue
            val, _ = check_thm5_extension(n, adj, qks)
            tested += 1
            if val is None or val < 1:
                fails += 1
                print(f"  !!! THM5 EXT FAIL on C5-blowup {blob_sizes}: val={val} !!!")
                print(f"      blockers={ {v: sorted(bl[v]) for v in range(n) if bl[v]} }")
            else:
                min_val = min(min_val, val)
    print(f"C5-blowup (non-co-bipartite alpha=2) Theorem 5 Extension: tested={tested}, fails={fails}, min_val={min_val}")

def test_cobip_universal_single_qk_strategy():
    print("\n=== TEST 3: Check if in Co-Bipartite D=(S1,S2), every blocked vertex x can just copy a blocker or neighbor? ===")
    # Wait: test a super clean candidate proof for ALL alpha(D)<=2:
    # For unblocked y: mu_y = Theorem 5 distribution.
    # For blocked x: what if mu_x is supported ONLY on QKs of the form {w, k} (w in B(x) unblocked) or {x, k}?
    # Wait: what if ALL w in B(x) are ALSO blocked?!
    # Let's check: in a blocked alpha<=2 digraph, can we ALWAYS pick a single QK or mixture from:
    #   (a) QKs containing a king of D[S1] or D[S2]?
    #   (b) Even better: check if every co-bipartite digraph has a SINGLE distribution mu in Delta(Q(D)) with
    #       Pr_{Q~mu}[v in N^+[Q]] >= 1/2 for all v (that's WLQK), AND check what QKs are in its support!
    rng = random.Random(999)
    n1, n2 = 5, 5
    n = 10
    tested = 0
    king_pair_fh_fails = 0
    for trial in range(100):
        adj = [set() for _ in range(n)]
        for u in range(n1):
            for v in range(u+1, n1):
                if rng.random() < 0.5: adj[u].add(v)
                else: adj[v].add(u)
        for u in range(n1, n):
            for v in range(u+1, n):
                if rng.random() < 0.5: adj[u].add(v)
                else: adj[v].add(u)
        for u in range(n1):
            for v in range(n1, n):
                r = rng.random()
                if r < 0.3: adj[u].add(v)
                elif r < 0.6: adj[v].add(u)
        if not all(any(v in adj[u] for u in range(n)) for v in range(n)):
            continue
        qks = all_qks_alpha2(n, adj)
        # Kings of D[S1] and D[S2]
        S1, S2 = set(range(n1)), set(range(n1, n))
        def kings(S):
            ks = set()
            for u in S:
                n1u = ({u} | (adj[u] & S))
                n2u = set(n1u)
                for w in n1u: n2u |= (adj[w] & S)
                if n2u == S: ks.add(u)
            return ks
        K1, K2 = kings(S1), kings(S2)
        # Restrict to QKs that intersect K1 union K2
        qks_K = [Q for Q in qks if (Q & (K1 | K2))]
        val = check_fh_lp(n, adj, qks_K)
        tested += 1
        if val < 1:
            king_pair_fh_fails += 1
    print(f"Co-bip (5,5) QKs intersecting (Kings(S1) u Kings(S2)): tested={tested}, FH_fails={king_pair_fh_fails}")

if __name__ == "__main__":
    test_f12_fh_4col()
    test_thm5_ext_general_alpha2()
    test_cobip_universal_single_qk_strategy()
