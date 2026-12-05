import random
from fractions import Fraction
from explore import (
    make_digraph, is_sf, is_sink_free, closed_out, two_out,
    is_indep, is_qk, is_out_kernel, all_qks, exact_fsp_lp, build_P7
)
from probe_t2_t3 import has_out_kernel, induced_sub

rng = random.Random(777)

def build_I_KH_M(rng, m_is_p7=False):
    if m_is_p7:
        nM, outM, _ = build_P7()
        nK = rng.randint(2, 4)
        nI = rng.randint(2, 4)
    else:
        nM = rng.randint(2, 3)
        arcsM = [(u, v) for u in range(nM) for v in range(nM) if u != v and rng.random() < 0.4]
        nM, outM, _ = make_digraph(nM, arcsM)
        nK = rng.randint(nM + 1, nM + 3) # force |K_H| > |H|/2!
        nI = rng.randint(2, 4)
    n = nI + nK + nM
    I = list(range(nI))
    K = list(range(nI, nI + nK))
    M = list(range(nI + nK, n))
    arcs = [(u + nI + nK, v + nI + nK) for u in range(nM) for v in outM[u]]
    # K dominates M
    for m in M:
        arcs.append((rng.choice(K), m))
        for k in K:
            if rng.random() < 0.25:
                arcs.append((k, m))
    # Random M -> K
    for m in M:
        for k in K:
            if rng.random() < 0.25:
                arcs.append((m, k))
    # Random I <-> (K U M), forcing SF on I and K
    for x in I:
        arcs.append((rng.choice(K + M), x))
        for h in K + M:
            if rng.random() < 0.2:
                arcs.append((x, h))
            if rng.random() < 0.2:
                arcs.append((h, x))
    for k in K:
        if not any(v == k for _, v in arcs):
            arcs.append((rng.choice(I + M), k))
    n, outD, inD = make_digraph(n, arcs)
    return n, outD, inD, set(I), set(K), set(M)

tested = 0
sp_ok = 0
fsp_ok = 0
ok_free = 0
thmC_ok = 0
for trial in range(120):
    m_p7 = (trial >= 80)
    n, outD, inD, I, K, M = build_I_KH_M(rng, m_is_p7=m_p7)
    if not is_sf(n, inD):
        continue
    tested += 1
    # Check Theorem C pair: Q0 = K, Q1 = (K \ N^+(U)) U U where U = I \ N^+(K)
    U = I - closed_out(n, outD, K)
    Q0 = K
    Q1 = (K - closed_out(n, outD, U)) | U
    assert is_qk(n, outD, Q0) and is_qk(n, outD, Q1)
    assert len(closed_out(n, outD, Q0) | closed_out(n, outD, Q1)) == n
    if len(Q0) + len(Q1) <= n:
        thmC_ok += 1
    # Check full Strong-P and FSP on smaller graphs (n <= 13)
    if n <= 13:
        qks = all_qks(n, outD)
        t, _, _, _ = exact_fsp_lp(n, outD, qks)
        if t is not None and t >= Fraction(1, 2):
            fsp_ok += 1
        else:
            print("FSP FAIL!", trial, t)
        c1s = [closed_out(n, outD, q) for q in qks]
        found_sp = any(len(qks[i]) + len(qks[j]) <= n and len(c1s[i] | c1s[j]) == n
                       for i in range(len(qks)) for j in range(i, len(qks)))
        if found_sp:
            sp_ok += 1
        else:
            print(f"  No Strong-P on trial={trial} n={n} |I|={len(I)} |K|={len(K)} |M|={len(M)} FSP={t}")
        has_ok, _ = has_out_kernel(n, outD)
        if not has_ok:
            ok_free += 1

print(f"Tested={tested}, ThmC_direct={thmC_ok}/{tested}, FSP={fsp_ok}, Strong-P={sp_ok}, OK-free={ok_free}")
