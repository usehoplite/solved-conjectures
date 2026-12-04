import random
from probe_universal_a2_and_a3 import get_B, get_non_adj, all_qks_alpha2, gen_alpha2

random.seed(7)
max_f_fails = 0
global_fails = 0
example_per_v = None
for n in [5, 6, 7, 8, 9]:
    for _ in range(400):
        adj = gen_alpha2(n, random.uniform(0.05, 0.5), random.uniform(0.0, 0.1))
        B = get_B(n, adj)
        M, _ = get_non_adj(n, adj)
        qks = all_qks_alpha2(n, adj, B, M)
        covs = []
        for q in qks:
            cm = 0
            for u in q: cm |= (1 << u) | adj[u]
            covs.append(cm)
        for _ in range(5):
            w = [random.randint(0, 4) for _ in range(n)]
            if sum(w) == 0: w[0] = 1
            W = sum(w)
            best_qk = max(sum(w[x] for x in range(n) if (cm >> x) & 1) for cm in covs)
            fs = []
            for v in range(n):
                nv = sum(w[x] for x in range(n) if (((1 << v) | adj[v]) >> x) & 1)
                mv = sum(w[x] for x in range(n) if (M[v] >> x) & 1)
                fs.append(nv + 0.5 * mv)
            max_f = max(fs)
            lb = 0.5 * W + 0.5 * sum(x*x for x in w) / W
            if best_qk < max_f - 1e-9:
                max_f_fails += 1
                if example_per_v is None:
                    example_per_v = (n, adj, w, best_qk, max_f, lb, fs, B, M, qks)
            if best_qk < lb - 1e-9:
                global_fails += 1
print(f"max_f_fails={max_f_fails}, global_fails={global_fails}")
if example_per_v:
    n, adj, w, bq, mf, lb, fs, B, M, qks = example_per_v
    print(f"Example where best_qk ({bq}) < max_f ({mf}), while lb={lb:.4f}: n={n}, w={w}")
    for u in range(n):
        print(f"  u={u}: adj={bin(adj[u])}, B={bin(B[u])}, M={bin(M[u])}, f={fs[u]}")
    print("  QKs:", qks)
