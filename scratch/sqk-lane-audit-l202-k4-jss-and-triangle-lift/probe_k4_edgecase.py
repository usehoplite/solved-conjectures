import random
from fractions import Fraction
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel, build_D14
)
from probe_k4_and_triangle import verify_jss

# Test: start from D14 (K={0,1,2,3}, C3={4,5,6}, P7={7..13}), add random arcs between P7 and {4,5,6}
# (and even between P7 and {0,1,2}?) and check all SP=0 instances!
def test_d14_adversarial_arcs(trials=200):
    rng = random.Random(204)
    sp0_cnt = 0
    has_2blocked = 0
    quarter_ok = 0
    for t in range(trials):
        out = build_D14()
        # Add random arcs between P7={7..13} and C3={4,5,6}
        for v in range(7, 14):
            for c in (4, 5, 6):
                r = rng.random()
                if r < 0.25:
                    out[v] |= (1 << c)
                elif r < 0.50:
                    out[c] |= (1 << v)
        qks, sp, ks = count_sp_and_ks(14, out, 0b1111)
        if sp > 0:
            continue
        sp0_cnt += 1
        # Check our 3 bases: B0={2,4}, B1={0,5}, B2={1,6}
        bases = [(1<<2)|(1<<4), (1<<0)|(1<<5), (1<<1)|(1<<6)]
        # For each v in P7, classify wrt each base: C (1-cov), F (free), X (blocked)
        bad_v = []
        for v in range(7, 14):
            c_cnt = f_cnt = x_cnt = 0
            for b in bases:
                # check if b -> v
                cov = any((out[u] >> v) & 1 for u in range(14) if (b >> u) & 1)
                blk = any((out[v] >> u) & 1 for u in range(14) if (b >> u) & 1)
                if cov: c_cnt += 1
                elif blk: x_cnt += 1
                else: f_cnt += 1
            if c_cnt == 0 and x_cnt >= 2:
                bad_v.append((v, c_cnt, f_cnt, x_cnt))
        if bad_v:
            has_2blocked += 1
        else:
            quarter_ok += 1
    print(f"Adversarial D14 + random(P7<->C3): {sp0_cnt}/{trials} had SP=0; of those, {quarter_ok}/{sp0_cnt} had ZERO 2-blocked-0-covered vertices (2-blocked={has_2blocked}).")

test_d14_adversarial_arcs(200)

# Also explicitly try to force a 2-blocked-0-covered vertex in D14 (v=7 -> 5,6, non-adj to 4)!
d14_try = build_D14()
d14_try[7] |= (1 << 5) | (1 << 6)
qks, sp, ks = count_sp_and_ks(14, d14_try, 0b1111)
disj = [q for q, _ in qks if (q & 0b1111) == 0]
print(f"Explicit D14 + (7->5,6): |QKs|={len(qks)}, |disj|={len(disj)}, SP={sp}")
