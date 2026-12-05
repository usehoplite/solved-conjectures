import random
from fractions import Fraction
from test_probes import exact_jss_lp, get_qks
from probe_alpha2_exact import is_sc, is_alpha_le_2, diam_ge_3, has_gen_in_dom, has_strong_p, gen_random_alpha2_sc

def analyze_structure(n, out):
    full = (1<<n) - 1
    r2 = []
    for u in range(n):
        a = (1<<u) | out[u]
        b = a
        for v in range(n):
            if (a>>v)&1: b |= out[v]
        r2.append(b)
    kings = [u for u in range(n) if r2[u] == full]
    has_case_a = False
    for x in range(n):
        far = full & ~r2[x]
        for y in range(n):
            if (far>>y)&1 and not ((out[y]>>x)&1):
                has_case_a = True
    # Check if every non-king x has a king in F(x)
    all_nonking_have_king_in_F = True
    for x in range(n):
        far = full & ~r2[x]
        if far != 0:
            if not any((far>>k)&1 for k in kings):
                all_nonking_have_king_in_F = False
    # Check if every independent pair is a QK
    qks = get_qks(n, out)
    qk_set = set(q for q, _ in qks)
    indep_pairs = []
    non_qk_indep_pairs = 0
    for i in range(n):
        for j in range(i+1, n):
            if not ((out[i]>>j)&1) and not ((out[j]>>i)&1):
                indep_pairs.append((i, j))
                if ((1<<i)|(1<<j)) not in qk_set:
                    non_qk_indep_pairs += 1
    # Check if there exists a Strong-P pair using ONLY kings
    king_sp = False
    for i in range(len(kings)):
        for j in range(i+1, len(kings)):
            u, v = kings[i], kings[j]
            if (((1<<u)|out[u]) | ((1<<v)|out[v])) == full:
                king_sp = True
    return {
        'case_b': not has_case_a,
        'n_kings': len(kings),
        'all_nk_king_in_F': all_nonking_have_king_in_F,
        'n_indep_pairs': len(indep_pairs),
        'non_qk_indep_pairs': non_qk_indep_pairs,
        'king_sp': king_sp,
        'sp': has_strong_p(n, qks),
        'n_qks': len(qks)
    }

rng = random.Random(777)
stats_A = {'tot':0, 'nk_king_F':0, 'no_king':0, 'sp':0, 'non_qk_pair':0}
stats_B = {'tot':0, 'nk_king_F':0, 'no_king':0, 'sp':0, 'king_sp':0, 'non_qk_pair':0}
for n in [7, 8, 9]:
    for _ in range(5000):
        out = gen_random_alpha2_sc(n, rng)
        if not is_sc(n, out) or not diam_ge_3(n, out) or has_gen_in_dom(n, out):
            continue
        st = analyze_structure(n, out)
        S = stats_B if st['case_b'] else stats_A
        S['tot'] += 1
        if st['all_nk_king_in_F']: S['nk_king_F'] += 1
        if st['n_kings'] == 0: S['no_king'] += 1
        if st['sp']: S['sp'] += 1
        if st['non_qk_indep_pairs'] > 0: S['non_qk_pair'] += 1
        if st['case_b'] and st['king_sp']: S['king_sp'] += 1

print("Case A stats:", stats_A)
print("Case B stats:", stats_B)
