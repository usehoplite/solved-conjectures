from fractions import Fraction
import random
from test_bipartisan_alpha2 import all_indep_sets_a2, np_set, npp_set, all_qks_a2

random.seed(42)
sf_total = 0
sf_maxis_not_qk = 0
sf_strict_gap = 0

for n in [4, 5, 6, 7, 8]:
    for trial in range(1000):
        adj = [0] * n
        non = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        random.shuffle(pairs)
        p_non = random.uniform(0.05, 0.5)
        for i, j in pairs:
            if random.random() < p_non and (non[i] & non[j]) == 0:
                non[i] |= (1 << j); non[j] |= (1 << i)
        p_digon = random.choice([0.0, 0.0, 0.25])
        for i in range(n):
            for j in range(i+1, n):
                if (non[i] >> j) & 1: continue
                r = random.random()
                if r < p_digon: adj[i] |= (1 << j); adj[j] |= (1 << i)
                elif r < p_digon + (1 - p_digon) / 2: adj[i] |= (1 << j)
                else: adj[j] |= (1 << i)
        # Check source-free (every vertex has at least one in-neighbor)
        in_m = [0] * n
        for u in range(n):
            for v in range(n):
                if (adj[u] >> v) & 1: in_m[v] |= (1 << u)
        if any(in_m[v] == 0 for v in range(n)):
            continue
        sf_total += 1
        qks = set(all_qks_a2(n, adj))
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
            sf_strict_gap += 1
            if sf_strict_gap <= 3:
                print(f"SF strict gap #{sf_strict_gap}: n={n}, adj={adj}, w={[str(x) for x in w]}, m_is={m_is}, m_qk={m_qk}")
        best_s = max(iss, key=lambda S: (w_mask(np_set(n, adj, S)), np_set(n, adj, S).bit_count()))
        if best_s not in qks:
            sf_maxis_not_qk += 1

print(f"Source-free alpha<=2: {sf_total} tested, max_IS not QK = {sf_maxis_not_qk}, strict gap (max_QK < max_IS) = {sf_strict_gap}")
