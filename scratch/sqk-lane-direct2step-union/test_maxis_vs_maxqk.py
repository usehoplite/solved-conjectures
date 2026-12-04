from fractions import Fraction
import random
from test_bipartisan_alpha2 import all_indep_sets_a2, np_set, npp_set, all_qks_a2

random.seed(777)
strict_gap = 0
max_gap = Fraction(0)
best_ex = None

for n in [4, 5, 6, 7, 8]:
    for trial in range(600):
        adj = [0] * n
        adj_non = [0] * n
        p_non = random.uniform(0.05, 0.5)
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        for i, j in pairs:
            if random.random() < p_non and (adj_non[i] & adj_non[j]) == 0:
                adj_non[i] |= (1 << j)
                adj_non[j] |= (1 << i)
        p_digon = random.choice([0.0, 0.0, 0.25])
        for i in range(n):
            for j in range(i+1, n):
                if (adj_non[i] >> j) & 1:
                    continue
                r = random.random()
                if r < p_digon:
                    adj[i] |= (1 << j); adj[j] |= (1 << i)
                elif r < p_digon + (1 - p_digon) / 2:
                    adj[i] |= (1 << j)
                else:
                    adj[j] |= (1 << i)
        qks = all_qks_a2(n, adj)
        iss = all_indep_sets_a2(n, adj)
        raw = [random.randint(0, 5) for _ in range(n)]
        if sum(raw) == 0: raw[0] = 1
        s = sum(raw)
        w = [Fraction(x, s) for x in raw]
        def w_mask(m):
            return sum(w[v] for v in range(n) if (m >> v) & 1)
        m_is = max(w_mask(np_set(n, adj, S)) for S in iss)
        m_qk = max(w_mask(np_set(n, adj, Q)) for Q in qks)
        if m_qk < m_is:
            strict_gap += 1
            if m_is - m_qk > max_gap:
                max_gap = m_is - m_qk
                best_ex = (n, adj[:], w[:], m_is, m_qk, qks)

print(f"Strict gap (max_QK < max_IS) in {strict_gap}/3000 random (D, w) with alpha<=2, max gap = {max_gap}")
if best_ex:
    n, adj, w, m_is, m_qk, qks = best_ex
    print(f"Biggest gap example: n={n}, adj={adj}, w={[str(x) for x in w]}")
    print(f"  max_IS={m_is}, max_QK={m_qk}, QKs={[[v for v in range(n) if (Q>>v)&1] for Q in qks]}")
