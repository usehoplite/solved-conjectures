#!/usr/bin/env python3
"""Reconstruct exact D14 (n=14, 56 QKs, 0 SP) and test 2-blocked-0-covered vertices in P1."""
from probe_k4_2blocked import build_D14_exact, all_qks, count_sp_and_disj, n_plus_closed

n, out = build_D14_exact()
qks = all_qks(n, out)
full = (1 << n) - 1
covs = [n_plus_closed(out, q) for q in qks]
shown = 0
for i in range(len(qks)):
    for j in range(i + 1, len(qks)):
        if (qks[i] & qks[j]) == 0 and (covs[i] | covs[j]) == full:
            print("SP pair:", [u for u in range(n) if (qks[i] >> u) & 1],
                  [u for u in range(n) if (qks[j] >> u) & 1])
            shown += 1
            if shown >= 5:
                break
    if shown >= 5:
        break

for m1 in range(8):
    out2 = out[:]
    for idx, a in enumerate((4, 5, 6)):
        if (m1 >> idx) & 1:
            out2[0] |= (1 << a)
    nqk, ndisj, nsp = count_sp_and_disj(n, out2, 0b1111)
    if nsp == 0:
        print(f"m1={bin(m1)}: |QKs|={nqk}, disj={ndisj}, SP={nsp}")
