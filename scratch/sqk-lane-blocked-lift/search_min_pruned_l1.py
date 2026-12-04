from fractions import Fraction
import random
from test_pruned_lemma1 import test_pruned_lemma1, n2_set, out_set
from probe_both import all_qks, induced_qks, all_nonempty_is

# First dissect C5(1,2)^+ back=[3] (n=10)
n = 10
adj = [0] * 10
for i in range(5):
    adj[i] |= (1 << ((i + 1) % 5)) | (1 << ((i + 2) % 5)) | (1 << (5 + i))
    adj[5 + ((i + 3) % 5)] |= (1 << i)
Qm = sum(1 << (5 + i) for i in range(5))
wm = {5 + i: Fraction(1, 5) for i in range(5)}
print("=== Dissecting C5(1,2)^+ back=[3] ===")
S = 1 << 0
N2S = n2_set(10, adj, S)
H2 = ((1 << 10) - 1) ^ N2S
print("S={0}: N++[0] =", [v for v in range(10) if (N2S >> v) & 1])
print("H2 = D - N++[0] =", [v for v in range(10) if (H2 >> v) & 1])
qps = induced_qks(10, adj, H2)
for Qp in qps:
    S_keep = S & ~out_set(10, adj, Qp)
    base = S_keep | Qp
    R = ((1 << 10) - 1) ^ n2_set(10, adj, base)
    print(f"  Q'={[v for v in range(10) if (Qp>>v)&1]}, S_keep={[v for v in range(10) if (S_keep>>v)&1]}, R={[v for v in range(10) if (R>>v)&1]}")
    for Qpp in induced_qks(10, adj, R):
        F_rep = Qpp | (base & ~out_set(10, adj, Qpp))
        print(f"    Q''={[v for v in range(10) if (Qpp>>v)&1]} -> F_rep={[v for v in range(10) if (F_rep>>v)&1]} (Q-wt={sum((F_rep>>(5+i))&1 for i in range(5))}/5)")

# Search for smaller Pruned-Lemma1 counterexamples (n=6, 7, 8, 9), oriented and general!
# Focus on sparse U->Q (each q has 1 in-neighbor in U) so U is forced!
rng = random.Random(2026)
for oriented in [True, False]:
    print(f"\n=== Searching smallest Pruned-Lemma1 CE (oriented={oriented}) ===")
    for n in [6, 7, 8, 9]:
        found = None
        for trial in range(1200):
            q_sz = n // 2 if n >= 6 else 3
            u_sz = n - q_sz
            adj = [0] * n
            # Dense tournament / oriented on U
            for i in range(u_sz):
                for j in range(i + 1, u_sz):
                    if oriented:
                        if rng.random() < 0.85:
                            if rng.random() < 0.5: adj[i] |= (1 << j)
                            else: adj[j] |= (1 << i)
                    else:
                        if rng.random() < 0.6: adj[i] |= (1 << j)
                        if rng.random() < 0.6: adj[j] |= (1 << i)
            # 1-to-1 or sparse U -> Q
            for i in range(q_sz):
                u = i % u_sz
                adj[u] |= (1 << (u_sz + i))
            # Back-arcs Q -> U
            p_back = rng.choice([0.2, 0.35, 0.5])
            for q in range(u_sz, n):
                for u in range(u_sz):
                    if not ((adj[u] >> q) & 1) and rng.random() < p_back:
                        adj[q] |= (1 << u)
            # Ensure source-free
            ok = True
            for u in range(u_sz):
                if not any((adj[x] >> u) & 1 for x in range(n)):
                    cands = [x for x in range(n) if x != u and (not oriented or not ((adj[u] >> x) & 1))]
                    if not cands: ok = False; break
                    adj[rng.choice(cands)] |= (1 << u)
            if not ok: continue
            Qm = sum(1 << q for q in range(u_sz, n))
            wm = {q: Fraction(1, q_sz) for q in range(u_sz, n)}
            bs, bp, ba = test_pruned_lemma1(n, adj, Qm, wm)
            if bp > Fraction(1, 2) and bp < Fraction(2, 1):
                found = (n, q_sz, adj, bs, bp, ba)
                break
        if found:
            n_, q_, adj_, bs, bp, ba = found
            print(f"  FOUND at n={n_}, |Q|={q_}: strict={bs}, pruned={bp}, any={ba}, adj={adj_}")
            break
        else:
            print(f"  n={n}: none in 1200 trials")
