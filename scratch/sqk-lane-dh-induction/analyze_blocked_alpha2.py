#!/usr/bin/env python3
"""
Find blocked alpha(D)<=2 digraphs where Bipartisan-Coveredness or 1-out-coveredness fails,
or where some vertex x is outside union(Q(D)), and inspect their exact DH and Fraction FH LP solutions.
"""
from fractions import Fraction
import random
from probe_blocked_alpha2 import all_qks, closed_out, maximal_qk_covs, exact_fh_lp, is_alpha_le2, blocked_info

def check_1out_covered(n, out, max_covs):
    bad = []
    for x in range(n):
        req = out[x] | (1 << x)
        if not any((m & req) == req for m in max_covs):
            bad.append(x)
    return bad

def build_blocked_outside_qk(n, rng):
    """
    Construct an alpha(D)<=2 digraph where vertex 0 is blocked and (ideally) outside union(Q(D))
    or fails 1-out-coveredness.
    Key idea: partition V\{0} into N+(0), N-(0), M(0).
    Make B(0) = N-(0) \ N++[0] nonempty (say 2+ vertices), and make B(0) hard for M(0) to 2-dominate!
    """
    # Choose |M(0)| = m_sz (e.g. 2 or 3), |N+(0)| = p_sz, |N-(0)| = n - 1 - m_sz - p_sz
    m_sz = rng.choice([2, 3])
    p_sz = rng.choice([2, 3])
    if 1 + m_sz + p_sz >= n - 1:
        return None
    M0 = list(range(1, 1 + m_sz))
    P0 = list(range(1 + m_sz, 1 + m_sz + p_sz))
    N0 = list(range(1 + m_sz + p_sz, n))
    # Pick blockers B0 subset of N0 (size >= 1)
    b_sz = rng.randint(1, min(3, len(N0)))
    B0 = N0[:b_sz]

    out = [0] * n
    # 0 -> P0, N0 -> 0
    for y in P0: out[0] |= (1 << y)
    for w in N0: out[w] |= (1 << 0)

    # M0 must be semicomplete (since alpha<=2 and all nonadjacent to 0)
    for i in range(len(M0)):
        for j in range(i + 1, len(M0)):
            u, v = M0[i], M0[j]
            if rng.random() < 0.5: out[u] |= (1 << v)
            else: out[v] |= (1 << u)

    # For every w in B0 and y in P0: NO arc y -> w! Either w -> y or nonadjacent
    for w in B0:
        for y in P0:
            if rng.random() < 0.65:
                out[w] |= (1 << y)

    # Orient remaining pairs (P0 x P0, N0 x N0, M0 x P0, M0 x N0, (N0\B0) x P0)
    # To make 0 fail 1-out-covered or outside union(Q(D)), bias B0 -> M0!
    for u in range(1, n):
        for v in range(u + 1, n):
            if u in M0 and v in M0: continue
            if (u in B0 and v in P0) or (v in B0 and u in P0): continue
            if (u in B0 and v in M0):
                if rng.random() < 0.8: out[u] |= (1 << v)
                elif rng.random() < 0.5: out[v] |= (1 << u)
            elif (v in B0 and u in M0):
                if rng.random() < 0.8: out[v] |= (1 << u)
                elif rng.random() < 0.5: out[u] |= (1 << v)
            else:
                r = rng.random()
                if r < 0.43: out[u] |= (1 << v)
                elif r < 0.86: out[v] |= (1 << u)

    if not is_alpha_le2(n, out):
        return None
    # Check source-free and in-dom-free
    in_m = [0] * n
    for u in range(n):
        for v in range(n):
            if (out[u] >> v) & 1: in_m[v] |= (1 << u)
    if any(in_m[v] == 0 for v in range(n)):
        return None
    for w in range(n):
        for v in range(n):
            if ((out[w] >> v) & 1) and ((in_m[w] & ~in_m[v]) == 0):
                return None
    return out

def main():
    rng = random.Random(20261204)
    found_not1out = 0
    found_outside = 0
    min_val = Fraction(999)
    examples = []

    for n in (7, 8, 9, 10):
        for _ in range(8000):
            out = build_blocked_outside_qk(n, rng)
            if out is None: continue
            qks = all_qks(n, out)
            max_covs, cov_to_q = maximal_qk_covs(n, out)
            bad1 = check_1out_covered(n, out, max_covs)
            uq = 0
            for q in qks: uq |= q
            out_v = [v for v in range(n) if not ((uq >> v) & 1)]
            if bad1 or out_v:
                if bad1: found_not1out += 1
                if out_v: found_outside += 1
                val, mu = exact_fh_lp(n, max_covs)
                if val < min_val: min_val = val
                if len(examples) < 5 and (bad1 and out_v):
                    examples.append((n, out, bad1, out_v, val, mu, cov_to_q, qks))
                elif len(examples) < 3 and bad1 and n <= 8:
                    examples.append((n, out, bad1, out_v, val, mu, cov_to_q, qks))

    print(f"Found not-1-out-covered={found_not1out}, vertex-outside-QK={found_outside}, min exact val_FH={min_val}")
    for idx, (n, out, bad1, out_v, val, mu, cov_to_q, qks) in enumerate(examples):
        bl = blocked_info(n, out)
        print(f"\n--- Example {idx+1}: n={n}, bad1={bad1}, outside_QK={out_v}, val_FH={val}, |Q(D)|={len(qks)} ---")
        for v in range(n):
            nb = [u for u in range(n) if (out[v] >> u) & 1]
            bls = [u for u in range(n) if (bl[v] >> u) & 1]
            print(f"  v={v}: N+={nb}, blockers={bls}")
        for v in bad1:
            qs = [([u for u in range(n) if (cov_to_q[m] >> u) & 1], str(p)) for m, p in mu[v].items()]
            print(f"  FH mu[{v}] = {qs}")

if __name__ == "__main__":
    main()
