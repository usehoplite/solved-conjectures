import random
from probe_all_t2 import all_qks, v1d_qks, get_in, reach1_set, reach2_set

def random_cograph(n, p_join=0.5, p_digon=0.25):
    if n == 1:
        return [0]
    k = random.randint(1, n - 1)
    g1 = random_cograph(k, p_join, p_digon)
    g2 = random_cograph(n - k, p_join, p_digon)
    out = [0] * n
    for u in range(k):
        out[u] = g1[u]
    for u in range(n - k):
        out[k + u] = g2[u] << k
    if random.random() < p_join:
        for u in range(k):
            for v in range(k, n):
                r = random.random()
                if r < p_digon:
                    out[u] |= (1 << v)
                    out[v] |= (1 << u)
                elif r < p_digon + (1 - p_digon) / 2:
                    out[u] |= (1 << v)
                else:
                    out[v] |= (1 << u)
    return out

# Test: for complete join D = D1 v D2 with |V1| >= |V2|,
# check BOTH t in V2 and t in V1:
# When there is NO V1D-QK contained in V2, what is min |Q| over V1D-QKs in V1?
# And does there ALWAYS exist a V1D-QK Q in V1 of size <= floor(n/2)? Even stronger: <= |V1|/2 or <= |V2| + 1?
random.seed(2026)
stats = {
    'tested': 0,
    't_in_V2_no_V2_qk': 0,
    't_in_V2_max_min_sz': 0,
    't_in_V2_max_excess_over_V1_half': -99,
    't_in_V1_no_V2_qk': 0,
    't_in_V1_max_min_sz': 0,
    't_in_V1_fails': 0,
    't_in_V2_fails': 0,
}
hard_ex = []

for trial in range(1500):
    n1 = random.randint(3, 6)
    n2 = random.randint(1, n1)
    n = n1 + n2
    g1 = random_cograph(n1, p_join=0.35, p_digon=0.2)
    g2 = random_cograph(n2, p_join=0.5, p_digon=0.2)
    out = [0] * n
    for u in range(n1): out[u] = g1[u]
    for u in range(n2): out[n1 + u] = g2[u] << n1
    p_dig = random.choice([0.0, 0.1, 0.25])
    p_fwd = random.uniform(0.2, 0.8)
    for u in range(n1):
        for v in range(n1, n):
            r = random.random()
            if r < p_dig:
                out[u] |= (1 << v); out[v] |= (1 << u)
            elif r < p_dig + (1 - p_dig) * p_fwd:
                out[u] |= (1 << v)
            else:
                out[v] |= (1 << u)
    in_m = get_in(n, out)
    if any(in_m[v] == 0 for v in range(n)):
        continue
    stats['tested'] += 1
    qks = all_qks(n, out)
    v1_mask = (1 << n1) - 1
    v2_mask = ((1 << n2) - 1) << n1
    for t in range(n):
        vq = v1d_qks(n, out, t, qks)
        vq_v2 = [q for q in vq if (q & v1_mask) == 0]
        vq_v1 = [q for q in vq if (q & v2_mask) == 0]
        if t >= n1:
            if not vq_v2:
                stats['t_in_V2_no_V2_qk'] += 1
                mn = min(q.bit_count() for q in vq_v1)
                stats['t_in_V2_max_min_sz'] = max(stats['t_in_V2_max_min_sz'], mn)
                stats['t_in_V2_max_excess_over_V1_half'] = max(stats['t_in_V2_max_excess_over_V1_half'], mn - (n1 // 2))
                if mn > n // 2:
                    stats['t_in_V2_fails'] += 1
                if mn > n1 // 2 and len(hard_ex) < 3:
                    hard_ex.append(('t_in_V2', n1, n2, out, t, mn))
        else:
            if not vq_v2:
                stats['t_in_V1_no_V2_qk'] += 1
                mn = min(q.bit_count() for q in vq_v1)
                stats['t_in_V1_max_min_sz'] = max(stats['t_in_V1_max_min_sz'], mn)
                if mn > n // 2:
                    stats['t_in_V1_fails'] += 1
                if mn > n1 // 2 and len(hard_ex) < 5:
                    hard_ex.append(('t_in_V1', n1, n2, out, t, mn))

print("Stats:", stats)
for ex in hard_ex:
    print("HARD:", ex[0], "n1=", ex[1], "n2=", ex[2], "t=", ex[4], "min_sz=", ex[5], "floor(n/2)=", (ex[1]+ex[2])//2)
