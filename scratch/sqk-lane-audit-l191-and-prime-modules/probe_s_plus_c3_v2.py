import random
from fractions import Fraction
from probe_d4_mod import find_qks, substitute, solve_lp_max_t
from probe_relaxed_hd import is_sc

H_sC3 = [set(), {2}, {3}, {1}]
P7_adj = [{(i + d) % 7 for d in (1, 2, 4)} for i in range(7)]
H_sP7 = [set()] + [{x + 1 for x in s} for s in P7_adj]

def test_pair(name, nS, adjS, v):
    N, adj = substitute(nS, adjS, v, 4, H_sC3)
    qks = find_qks(N, adj)
    t_jss, _ = solve_lp_max_t(N, qks, "jss")
    print(f"{name} (nS={nS}, SC={is_sc(nS, adjS)}, v={v}) -> s+C3 (N={N}, #QKs={len(qks)}): jss={t_jss}")
    if t_jss < Fraction(5, 9):
        N2, adj2 = substitute(nS, adjS, v, 8, H_sP7)
        qks2 = find_qks(N2, adj2)
        t2, _ = solve_lp_max_t(N2, qks2, "jss")
        print(f"  -> s+P7 (N={N2}, #QKs={len(qks2)}): jss={t2}")
    return t_jss

# Test our 5-cycle + chords construction:
# 3->1->2->0->4->3, plus 3->2, plus 0->1, 0->3
test_pair("C5_chord1", 5, [{1, 3, 4}, {2}, {0}, {1, 2}, {3}], 2)
# Check QKs of C5_chord1:
adj_c5 = [{1, 3, 4}, {2}, {0}, {1, 2}, {3}]
print("  QKs of C5_chord1:", [sorted(Q) for Q, _ in find_qks(5, adj_c5)])

# What if we check ALL vertices v of random n=4,5,6,7 digraphs directly for S[v <- s+C3] having jss < 1/2
# WITHOUT the over-strict check_s_plus_c3 filter!
# Actually, notice we can compute the EXACT LP of S[v <- ({s} + T_k)] purely on S!
# Let's check: in S[v <- ({s} + T_k)]:
#   - QK avoiding M: Q_S in QK(S) with v not in Q_S.
#   - QK hitting M: Q_S in QK(S) with v in Q_S:
#       * ALWAYS allows (Q_S \ {v}) u {s, m} (covers s with prob 1, m with prob alpha)
#       * If (Q_S \ {v}) 2-reaches v in S, ALSO allows (Q_S \ {v}) u {m} (avoids s, covers m with prob alpha)!
# Wait: can we ALSO have Q_S \ {v} u {s} (without m)? ONLY if Q_S \ {v} 2-reaches v in S! (which covers s, NOT m!)
# So if we test S[v <- s+C3] directly on random S (n=4,5,6), it's super fast!

rng = random.Random(999)
min_jss = Fraction(1)
checked = 0
for trial in range(1500):
    nS = rng.choice([4, 5, 6])
    adjS = [set() for _ in range(nS)]
    p = rng.uniform(0.3, 0.65)
    for i in range(nS):
        for j in range(i + 1, nS):
            if rng.random() < p:
                if rng.random() < 0.5:
                    adjS[i].add(j)
                else:
                    adjS[j].add(i)
    in_deg = [0] * nS
    for u in range(nS):
        for v in adjS[u]:
            in_deg[v] += 1
    if any(d == 0 for d in in_deg):
        continue
    qksS = find_qks(nS, adjS)
    if not qksS or len(qksS) > 15:
        continue
    # prioritize vertices v with smallest Pr[v in N+(Q)] or in_v disjoint from used
    used = set()
    for Q, _ in qksS:
        used |= Q
    for v in range(nS):
        in_v = {u for u in range(nS) if v in adjS[u]}
        if in_v & used:
            continue
        checked += 1
        N, adj = substitute(nS, adjS, v, 4, H_sC3)
        qks = find_qks(N, adj)
        if len(qks) > 45:
            continue
        t_jss, _ = solve_lp_max_t(N, qks, "jss")
        if t_jss < min_jss:
            min_jss = t_jss
            print(f"New min jss = {t_jss} at trial={trial}, nS={nS}, SC={is_sc(nS, adjS)}, v={v}, adjS={[sorted(s) for s in adjS]}")
            if t_jss < Fraction(1, 2):
                break
    if min_jss < Fraction(1, 2):
        break
print(f"Done. Checked {checked} pairs. min_jss = {min_jss}")
