from fractions import Fraction
import random
from probe_target3_lp import is_alpha_le_2, is_sc

def test_adversarial_bhit():
    # Construct adversarial graph where B = {b} has ONLY b -> u (for u in I*),
    # and L2 -> b so b is NOT a 1-QK, and try to make B_hit < 1/2 under Heavy-IS-free!
    # Wait: if b in B has NO arc to L1 and NO arc to L2, then for any x in L1:
    # since b in B = V \ R2(I*), x does NOT have an arc to b!
    # And if b does NOT have an arc to x, then {b, x} is an INDEPENDENT SET!
    # Since alpha(D) <= 2, if b has NO arc to x1, x2 in L1, then x1 and x2 MUST be adjacent!
    # Even better: if b has NO arc to ANY x in L1, then for any x in L1, {b, x} is independent!
    # Let's check: in fact, if {b, x} is independent, is {b, x} a QK?!
    # b -> u -> L1 -> L2, and x is in L1!
    # Let's run an unbiased random + SA search without forcing b -> L1!
    rng = random.Random(42)
    for n in [6, 7, 8]:
        best_bhit = 2.0
        best_both = 2.0
        best_case = None
        valid = 0
        for trial in range(4000):
            # Build random alpha<=2 digraph where 0 does NOT 2-reach n-1
            out = [0]*n
            # Partition: 0 (in I*), L1 = {1..k}, L2 = {k+1..n-2}, B = {n-1}
            k = rng.randint(1, n - 3)
            b = n - 1
            for v in range(1, k+1):
                out[0] |= (1 << v)
            # NO arc 0 -> b, NO arc L1 -> b!
            # b -> 0 (required since alpha<=2 or lex-max)
            out[b] |= (1 << 0)
            # random arcs b -> L1 (with low prob!)
            for v in range(1, k+1):
                if rng.random() < 0.2: out[b] |= (1 << v)
            # L1 -> L2 (each u in L2 gets at least one from L1)
            for u in range(k+1, b):
                v = rng.randint(1, k)
                out[v] |= (1 << u)
                for v2 in range(1, k+1):
                    if rng.random() < 0.3: out[v2] |= (1 << u)
                    if rng.random() < 0.3: out[u] |= (1 << v2)
                # u -> b or b -> u
                r = rng.random()
                if r < 0.6: out[u] |= (1 << b)
                elif r < 0.8: out[b] |= (1 << u)
                if rng.random() < 0.4: out[u] |= (1 << 0)
            # Inside L1 and L2: make tournament + occasional missing/digon
            for u in range(1, b):
                for v in range(u+1, b):
                    if not ((out[u]>>v)&1) and not ((out[v]>>u)&1):
                        r = rng.random()
                        if r < 0.45: out[u] |= (1 << v)
                        elif r < 0.9: out[v] |= (1 << u)
            if not is_alpha_le_2(n, out) or not is_sc(n, out):
                continue
            # Check if we can find Heavy-IS-free weights where I* = {0} (or B(I*) != empty) and B_hit < 1/2!
            # Quick test with 20 random weight vectors biased toward L1
            allm = (1 << n) - 1
            r2 = [0]*n
            for i in range(n):
                r = (1 << i) | out[i]
                for j in range(n):
                    if (out[i] >> j) & 1: r |= out[j]
                r2[i] = r
            IS_list = [(1 << i, out[i], r2[i]) for i in range(n)]
            for i in range(n):
                for j in range(i+1, n):
                    if not ((out[i]>>j)&1) and not ((out[j]>>i)&1):
                        IS_list.append(((1<<i)|(1<<j), out[i]|out[j], r2[i]|r2[j]))
            QKs = [(s, s|o) for s, o, rr in IS_list if rr == allm]
            for _ in range(15):
                w = [rng.randint(1, 20) for _ in range(n)]
                for v in range(1, k+1): w[v] += rng.randint(10, 40)
                W = sum(w)
                # Check Heavy-IS-free
                his_ok = True
                for s, o, _ in IS_list:
                    ws = sum(w[i] for i in range(n) if (s>>i)&1)
                    wo = sum(w[i] for i in range(n) if (o>>i)&1)
                    if wo <= ws:
                        his_ok = False
                        break
                if not his_ok: continue
                # Find lex-max I*
                best_key = (-1, -1)
                best_rr = 0
                for s, o, rr in IS_list:
                    np = s | o
                    wnp = sum(w[i] for i in range(n) if (np>>i)&1)
                    key = (wnp, np.bit_count())
                    if key > best_key:
                        best_key = key
                        best_rr = rr
                B_mask = allm ^ best_rr
                if B_mask == 0: continue
                valid += 1
                bhit = 0.0
                best_c = [0.0]*n
                for s, np in QKs:
                    val = sum(w[i] for i in range(n) if (np>>i)&1) / W
                    if s & B_mask: bhit = max(bhit, val)
                    for i in range(n):
                        if (s>>i)&1: best_c[i] = max(best_c[i], val)
                phi = sum((w[i]/W) * best_c[i] for i in range(n))
                if bhit < best_bhit:
                    best_bhit = bhit
                    best_case = (out[:], w[:], B_mask, bhit, phi)
                if max(bhit, phi) < best_both:
                    best_both = max(bhit, phi)
        print(f"n={n}: HIS+nonQK_I*={valid}, min_B_hit={best_bhit:.5f}, min_max(B_hit,Phi)={best_both:.5f}")
        if best_case and best_bhit < 0.5:
            out_b, w_b, bm, bh, ph = best_case
            print(f"  B_hit < 1/2 WITNESS: B_mask={bin(bm)}, B_hit={bh:.5f}, Phi={ph:.5f}, w={w_b}")
            arcs = [(u, v) for u in range(n) for v in range(n) if (out_b[u]>>v)&1]
            print(f"  arcs={arcs}")

test_adversarial_bhit()
