from fractions import Fraction
import random
from itertools import product

from probe_both import all_qks, induced_qks, all_nonempty_is, exact_lp_game_value

def n2_set(n, adj, mask):
    res = mask
    out1 = 0
    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        out1 |= adj[u]
        tmp ^= lsb
    res |= out1
    tmp = out1
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        res |= adj[u]
        tmp ^= lsb
    return res

def out_set(n, adj, mask):
    res = 0
    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        u = lsb.bit_length() - 1
        res |= adj[u]
        tmp ^= lsb
    return res

def test_pruned_lemma1(n, adj, Q_mask, w_map, allow_prune=True):
    """
    Test Pruned-Lemma1 on (n, adj, Q_mask, w_map).
    Check over ALL in-cover maps u: Q -> N^-(Q) (when product is small) or all U=N^-(Q),
    all Lemma-1 IS S subseteq U with w'(N^+_U[S]) > 1/2,
    all Q' in Q(D - N^{++}[S]),
    and pruned repair of (S_keep U Q') on R = V \ N^{++}[S_keep U Q'].
    Returns (best_weight, details).
    """
    full = (1 << n) - 1
    Q_verts = [v for v in range(n) if (Q_mask >> v) & 1]
    in_adj = [0] * n
    for u in range(n):
        out = adj[u]
        while out:
            lsb = out & -out
            v = lsb.bit_length() - 1
            in_adj[v] |= (1 << u)
            out ^= lsb

    all_D_qks, _ = all_qks(n, adj)
    all_D_qks_set = set(all_D_qks)

    # Enumerate pushback maps (up to 64)
    in_choices = []
    for q in Q_verts:
        ins = [u for u in range(n) if ((in_adj[q] >> u) & 1) and not ((Q_mask >> u) & 1)]
        in_choices.append(ins)

    total_maps = 1
    for c in in_choices:
        total_maps *= len(c)

    if total_maps <= 128:
        maps = list(product(*in_choices))
    else:
        rng = random.Random(123)
        maps = [tuple(rng.choice(c) for c in in_choices) for _ in range(64)]

    best_w = Fraction(2)
    best_strict_w = Fraction(2)  # without pruning Q'
    best_any_l1 = Fraction(2)    # best over ANY QK F subseteq S_keep U Q' U R

    for u_map in maps:
        U_mask = 0
        w_prime = {}
        for q, u in zip(Q_verts, u_map):
            U_mask |= (1 << u)
            w_prime[u] = w_prime.get(u, Fraction(0)) + w_map[q]
        IS_U = all_nonempty_is(n, adj, U_mask)
        for S in IS_U:
            # Check Lemma 1 condition: w'(N^+_U[S]) > 1/2
            dom1_U = (S | out_set(n, adj, S)) & U_mask
            cov = sum(w_prime.get(u, Fraction(0)) for u in range(n) if (dom1_U >> u) & 1)
            if cov <= Fraction(1, 2):
                continue
            N2S = n2_set(n, adj, S)
            H2 = full ^ N2S
            qprimes = induced_qks(n, adj, H2)
            for Qp in qprimes:
                S_keep = S & ~out_set(n, adj, Qp)
                base = S_keep | Qp
                dom_base = n2_set(n, adj, base)
                R = full ^ dom_base
                if R == 0:
                    # Already a QK!
                    if base in all_D_qks_set:
                        wt = sum(w_map[q] for q in Q_verts if (base >> q) & 1)
                        if wt < best_strict_w:
                            best_strict_w = wt
                        if wt < best_w:
                            best_w = wt
                        if wt < best_any_l1:
                            best_any_l1 = wt
                else:
                    # Repair via Q'' in Q(D[R])
                    q2s = induced_qks(n, adj, R)
                    for Qpp in q2s:
                        # Strict repair: Qpp U (base \ N^+(Qpp))
                        F_rep = Qpp | (base & ~out_set(n, adj, Qpp))
                        if F_rep in all_D_qks_set:
                            wt = sum(w_map[q] for q in Q_verts if (F_rep >> q) & 1)
                            if wt < best_strict_w:
                                best_strict_w = wt
                            if allow_prune:
                                for F in all_D_qks:
                                    if (F & F_rep) == F:
                                        wF = sum(w_map[q] for q in Q_verts if (F >> q) & 1)
                                        if wF < best_w:
                                            best_w = wF
                            else:
                                if wt < best_w:
                                    best_w = wt
                    # Also check ANY QK F subseteq base | R
                    allowed = base | R
                    for F in all_D_qks:
                        if (F & allowed) == F:
                            wF = sum(w_map[q] for q in Q_verts if (F >> q) & 1)
                            if wF < best_any_l1:
                                best_any_l1 = wF
    return best_strict_w, best_w, best_any_l1

# First check G6_A5 (correct cyclic back-arcs: q_1->0, q_2->1, q_0->2)
adj_g6 = [0] * 6
for i in range(3):
    for j in range(3):
        if i != j:
            adj_g6[i] |= (1 << j)
    adj_g6[i] |= (1 << (i + 3))
    adj_g6[(i + 1) % 3 + 3] |= (1 << i)
Q_g6 = (1<<3)|(1<<4)|(1<<5)
w_g6 = {3: Fraction(1,3), 4: Fraction(1,3), 5: Fraction(1,3)}

from probe_both import test_a5_pruned_exact
test_a5_pruned_exact(6, adj_g6, Q_g6, "G6_A5 (correct cyclic back-arcs)")
print("G6_A5 Pruned-Lemma1:", test_pruned_lemma1(6, adj_g6, Q_g6, w_g6))

# Now test Pruned-Lemma1 on random oriented and general digraphs (n=5..9)
rng = random.Random(77)
for oriented in [True, False]:
    worst_strict = Fraction(0)
    worst_pruned = Fraction(0)
    worst_any = Fraction(0)
    worst_ex = None
    for trial in range(500):
        n = rng.randint(5, 9)
        q_sz = rng.randint(3, min(5, n - 2))
        u_sz = n - q_sz
        adj = [0] * n
        for i in range(u_sz):
            for j in range(i + 1, u_sz):
                if oriented:
                    if rng.random() < 0.7:
                        if rng.random() < 0.5: adj[i] |= (1 << j)
                        else: adj[j] |= (1 << i)
                else:
                    if rng.random() < 0.5: adj[i] |= (1 << j)
                    if rng.random() < 0.5: adj[j] |= (1 << i)
        for q in range(u_sz, n):
            u0 = rng.randrange(u_sz)
            adj[u0] |= (1 << q)
            for u in range(u_sz):
                if u == u0: continue
                if oriented:
                    r = rng.random()
                    if r < 0.25: adj[u] |= (1 << q)
                    elif r < 0.65: adj[q] |= (1 << u)
                else:
                    if rng.random() < 0.25: adj[u] |= (1 << q)
                    if rng.random() < 0.45: adj[q] |= (1 << u)
        ok = True
        for u in range(u_sz):
            if not any((adj[x] >> u) & 1 for x in range(n)):
                cands_in = [x for x in range(n) if x != u and (not oriented or not ((adj[u] >> x) & 1))]
                if not cands_in:
                    ok = False; break
                adj[rng.choice(cands_in)] |= (1 << u)
        if not ok:
            continue
        Q_mask = sum(1 << q for q in range(u_sz, n))
        w_map = {q: Fraction(1, q_sz) for q in range(u_sz, n)}
        bs, bp, ba = test_pruned_lemma1(n, adj, Q_mask, w_map)
        if bs > worst_strict:
            worst_strict = bs
            worst_ex = (n, q_sz, adj, bs, bp, ba)
        if bp > worst_pruned:
            worst_pruned = bp
        if ba > worst_any:
            worst_any = ba
    print(f"oriented={oriented}: worst_strict={worst_strict}, worst_pruned={worst_pruned}, worst_any={worst_any}")
    if worst_strict > Fraction(1, 2):
        print("  Example:", worst_ex)
