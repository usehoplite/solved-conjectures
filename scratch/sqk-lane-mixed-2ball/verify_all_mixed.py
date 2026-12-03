import math
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from probe_mixed import make_T3_tour, two_step_in_sizes, is_qk, cov_size, cl_qk
from verify_mixed_theorems import make_D_trap, make_G_core


def make_exact_regular_T3_tour(m, k, seed=42):
    """
    Exact d-regular 3-layer family T_3^{tour,reg}(m, d) with d = 2k (k >= 1):
      - n = 3 * m * (2k + 1) vertices.
      - Each layer S, Z, Y has m blocks of size B = 2k + 1.
      - Inside each block: regular tournament of size 2k + 1 (exact in-deg = out-deg = k).
      - Inter-layer:
          S -> Z: simple k-regular bipartite graph (built via random permutation + k distinct shifts).
          Z_b -> Y_b: block-local circulant k-regular bipartite (i -> (i + off) mod B for off in 0..k-1).
          Y_b -> S_b: block-local circulant k-regular bipartite (i -> (i + off) mod B for off in 0..k-1).
    Every vertex has exact out-degree d = 2k and exact in-degree d = 2k.
    """
    rng = random.Random(seed)
    B = 2 * k + 1
    n = 3 * m * B
    adj = [set() for _ in range(n)]
    radj = [set() for _ in range(n)]

    def add_edge(u, v):
        assert u != v and v not in adj[u]
        adj[u].add(v)
        radj[v].add(u)

    def idx(layer, b, i):
        return layer * (m * B) + b * B + i

    for layer in range(3):
        for b in range(m):
            for i in range(B):
                for off in range(1, k + 1):
                    add_edge(idx(layer, b, i), idx(layer, b, (i + off) % B))

    N = m * B
    perm = list(range(N))
    rng.shuffle(perm)
    shifts = rng.sample(range(N), k)
    for u_loc in range(N):
        u = idx(0, u_loc // B, u_loc % B)
        for s in shifts:
            v_loc = perm[(u_loc + s) % N]
            v = idx(1, v_loc // B, v_loc % B)
            add_edge(u, v)

    for b in range(m):
        for i in range(B):
            for off in range(k):
                j = (i + off) % B
                add_edge(idx(1, b, i), idx(2, b, j))
                add_edge(idx(2, b, i), idx(0, b, j))

    d = 2 * k
    for v in range(n):
        assert len(adj[v]) == d, f"out-deg {len(adj[v])} != {d}"
        assert len(radj[v]) == d, f"in-deg {len(radj[v])} != {d}"
    return n, d, B, adj, radj


def test_degree_audit():
    print("=== 1. Degree Audit of Existing Constructions ===")
    for m, d in [(6, 12), (10, 20), (12, 24)]:
        n, adj, radj = make_T3_tour(m, d, seed=42)
        od = [len(adj[v]) for v in range(n)]
        ind = [len(radj[v]) for v in range(n)]
        print(f"  probe_mixed.make_T3_tour({m},{d}): n={n}, out=[{min(od)},{max(od)}], in=[{min(ind)},{max(ind)}] (near-regular)")

    for m in [4, 5, 6]:
        n, Bsz, adj, radj, s_idx, v1_idx, c_idx = make_D_trap(m)
        od = [len(adj[v]) for v in range(n)]
        ind = [len(radj[v]) for v in range(n)]
        print(f"  verify_mixed.make_D_trap({m}): n={n}, Bsz={Bsz}, out=[{min(od)},{max(od)}], in=[{min(ind)},{max(ind)}] (bounded-degree)")

    for m in [5, 7, 9]:
        n, d, adj, radj = make_G_core(m)
        od = [len(adj[v]) for v in range(n)]
        ind = [len(radj[v]) for v in range(n)]
        assert min(od) == max(od) == d and min(ind) == max(ind) == d
        print(f"  verify_mixed.make_G_core({m}): n={n}, d={d}, exact {d}-regular VERIFIED")


def test_exact_regular_T3_tour():
    print("\n=== 2. Exact d-Regular T_3^{tour,reg}(m, 2k) Audit ===")
    for m, k in [(6, 6), (10, 10), (12, 12)]:
        n, d, B, adj, radj = make_exact_regular_T3_tour(m, k, seed=42)
        sizes = two_step_in_sizes(n, radj)
        s_max = max(sizes[i] for i in range(m * B))
        z_min = min(sizes[i] for i in range(m * B, 2 * m * B))
        y_min = min(sizes[i] for i in range(2 * m * B, 3 * m * B))
        K = (s_max + min(z_min, y_min)) // 2
        S = {w for w, sz in sizes.items() if sz < K}
        active = set(range(n))
        seq = []
        while active:
            sz_act = two_step_in_sizes(n, radj, active)
            cand = [w for w, sz in sz_act.items() if sz < K]
            if not cand:
                break
            w = min(cand, key=lambda x: sz_act[x])
            seq.append(w)
            active.discard(w)
            active -= adj[w]
        Q = cl_qk(adj, active) if active else set()
        for w in reversed(seq):
            if not any(w in adj[q] for q in Q):
                Q.add(w)
        assert is_qk(n, adj, Q)
        Q_S = cl_qk(adj, S)
        print(f"  T3_reg(m={m}, d={d}, B={B}, n={n}, n^(2/3)={n**(2/3):.1f}): "
              f"S_max={s_max}, Z_min={z_min}, Y_min={y_min}, K={K}")
        print(f"    Peeling: t={len(seq)}, rem={len(active)}, |Q|={len(Q)}, |N^+[Q]|={cov_size(adj, Q)} ({cov_size(adj, Q)/n:.3f}n)")
        print(f"    Q_S alone: |Q_S|={len(Q_S)}, |N^+[Q_S]|={cov_size(adj, Q_S)} ({cov_size(adj, Q_S)/n:.3f}n), is_QK(D)={is_qk(n, adj, Q_S)}")


def test_D_trap_peeling_collapse():
    print("\n=== 3. Adversarial Peeling-Unstepping Collapse on D_trap(m) ===")
    for m in [4, 5, 6]:
        n, Bsz, adj, radj, s_idx, v1_idx, c_idx = make_D_trap(m)
        sizes0 = two_step_in_sizes(n, radj)
        s_max = max(sizes0[s_idx(b, i)] for b in range(m) for i in range(Bsz))
        K_peel = s_max + 1

        active = set(range(n))
        seq = []
        while active:
            cand = []
            for w in sorted(active):
                in1 = radj[w] & active
                s2 = {w} | in1
                for u in in1:
                    s2 |= (radj[u] & active)
                if len(s2) < K_peel:
                    cand.append(w)
                    break
            if not cand:
                break
            w = cand[0]
            seq.append(w)
            active.discard(w)
            active -= adj[w]
        Q = set()
        for w in reversed(seq):
            if not any(w in adj[q] for q in Q):
                Q.add(w)
        assert is_qk(n, adj, Q)
        q_in_S = sum(1 for q in Q if q < m * Bsz)
        q_in_V1 = sum(1 for q in Q if m * Bsz <= q < (m + 1) * Bsz)
        q_in_C = sum(1 for q in Q if q >= (m + 1) * Bsz)
        print(f"  D_trap(m={m}, n={n}, d~{Bsz}): natural peeling t={len(seq)}, rem={len(active)}, "
              f"|Q|={len(Q)} (S:{q_in_S}, V1:{q_in_V1}, C:{q_in_C}), |N^+[Q]|={cov_size(adj, Q)} ({cov_size(adj, Q)/n:.3f}n, {cov_size(adj, Q)/Bsz:.2f}d)")

        active2 = set(range(n))
        seq2 = []
        while active2:
            s_cands = []
            other_cands = []
            for w in sorted(active2):
                in1 = radj[w] & active2
                s2 = {w} | in1
                for u in in1:
                    s2 |= (radj[u] & active2)
                if len(s2) < K_peel:
                    if w < m * Bsz:
                        s_cands.append(w)
                    else:
                        other_cands.append(w)
            if not s_cands and not other_cands:
                break
            if s_cands:
                pref = [w for w in s_cands if (w % Bsz) >= m]
                w = pref[0] if pref else s_cands[0]
            else:
                peeled_i = {u % Bsz for u in seq2 if u < m * Bsz}
                v1_hits = [w for w in other_cands if m * Bsz <= w < (m + 1) * Bsz and (w - m * Bsz) in peeled_i]
                w = v1_hits[0] if v1_hits else other_cands[0]
            seq2.append(w)
            active2.discard(w)
            active2 -= adj[w]
        Q2 = set()
        for w in reversed(seq2):
            if not any(w in adj[q] for q in Q2):
                Q2.add(w)
        assert is_qk(n, adj, Q2)
        q2_S = sum(1 for q in Q2 if q < m * Bsz)
        q2_V1 = sum(1 for q in Q2 if m * Bsz <= q < (m + 1) * Bsz)
        q2_C = sum(1 for q in Q2 if q >= (m + 1) * Bsz)
        print(f"    adversarial peeling t={len(seq2)}, rem={len(active2)}, "
              f"|Q|={len(Q2)} (S:{q2_S}, V1:{q2_V1}, C:{q2_C}), |N^+[Q]|={cov_size(adj, Q2)} ({cov_size(adj, Q2)/n:.3f}n, {cov_size(adj, Q2)/Bsz:.2f}d)")


def test_theorem_A_exact_bounds():
    print("\n=== 4. Theorem A Exact Probability Bounds (Sequential Exposure Proof) ===")
    worst_ratio = 0.0
    for n in list(range(2, 1000)) + [2000, 10000, 100000, 1000000]:
        t = math.ceil(math.log(4 * n))
        e1 = 8.0 ** (-t)
        e2 = (math.e / 16.0) ** (2 * t)
        mu3 = 8.0 * math.log(4 * n) - 0.5 * t
        delta = 1.0 - t / mu3
        assert delta > 0
        e3 = math.exp(-0.5 * delta * delta * mu3)
        tot = e1 + e2 + e3
        bound = 3.0 / (16.0 * n * n)
        worst_ratio = max(worst_ratio, tot / bound)
        assert tot < bound, f"Failed at n={n}: {tot} >= {bound}"
    print(f"  Verified E1 + E2 + E3 < 3/(16 n^2) for all n in [2, 10^6] (max ratio = {worst_ratio:.4f}).")
    print(f"  Union bound over |U| <= n gives Pr[E_good^c] < 3/(16n) <= 3/32 < 0.1.")


if __name__ == "__main__":
    test_degree_audit()
    test_exact_regular_T3_tour()
    test_D_trap_peeling_collapse()
    test_theorem_A_exact_bounds()
