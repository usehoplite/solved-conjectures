from fractions import Fraction
import itertools
import random

# ============================================================
# PART 1: Verify W21_Cor2E1 & W24_Cor2E1
# ============================================================
def verify_cor2e1_witness(c3_len):
    nH = 6 + c3_len
    nK = 9
    n = nH + nK
    adj = [set() for _ in range(n)]
    for i in range(3):
        adj[i].add((i + 1) % 3)
        adj[3 + i].add(3 + (i + 1) % 3)
    for i in range(c3_len):
        adj[6 + i].add(6 + (i + 1) % c3_len)
    for j in range(3):
        qj = nH + j
        adj[j].add(qj)
        adj[3 + j].add(qj)
        for idx in range(j, c3_len, 3):
            adj[qj].add(6 + idx)
    for i in range(6):
        ki = nH + 3 + i
        adj[ki].add(i)
        adj[6 + (i % c3_len)].add(ki)
        adj[6 + ((i + 1) % c3_len)].add(ki)

    in_deg = [0] * n
    out_deg = [0] * n
    has_digon = False
    for u in range(n):
        out_deg[u] = len(adj[u])
        for v in adj[u]:
            assert u != v
            in_deg[v] += 1
            if u in adj[v]:
                has_digon = True
    K = set(range(nH, n))
    for u in K:
        assert not (adj[u] & K)
    covK = set(K)
    for u in K:
        covK |= adj[u]
    assert covK == set(range(n))
    assert all(d == 2 for d in in_deg)
    assert all(d >= 1 for d in out_deg)
    assert not has_digon

    if c3_len % 2 == 0:
        I3_list = [set(range(6 + p, 6 + c3_len, 2)) for p in (0, 1)]
    else:
        I3_list = [{6 + ((u3 + 1 + 2 * t) % c3_len) for t in range(c3_len // 2)}
                   for u3 in range(c3_len)]

    total_u = 0
    passes_2E = 0
    for a in range(3):
        for b in range(3):
            for I3 in I3_list:
                total_u += 1
                I = {a, 3 + b} | I3
                in_I = set()
                for x in I:
                    in_I |= adj[x]
                Bu = K - in_I
                if not any((adj[k] & I) for k in Bu):
                    passes_2E += 1
    print(f"[Cor 2.E.1] c3_len={c3_len}: n={n}, |H|={nH}, |K|={nK}, oriented=True, "
          f"2-in-reg=True, sink-free=True, Thm 2.E passes={passes_2E}/{total_u}")

# ============================================================
# PART 2: Probe |B|=4, alpha(D)<=2 C4-proxy-cycle JSS
# ============================================================
def get_all_qks_alpha2(n, adj):
    out1 = [adj[u] | {u} for u in range(n)]
    out2 = []
    for u in range(n):
        s = set(out1[u])
        for v in adj[u]:
            s |= adj[v]
        out2.append(s)
    full = set(range(n))
    qks = []
    for u in range(n):
        if out2[u] == full:
            qks.append(frozenset([u]))
    for u in range(n):
        for v in range(u + 1, n):
            if v not in adj[u] and u not in adj[v]:
                if (out2[u] | out2[v]) == full:
                    qks.append(frozenset([u, v]))
    return qks, out1

def check_alpha2_and_sf(n, adj):
    in_deg = [0] * n
    for u in range(n):
        for v in adj[u]:
            if u == v:
                return False
            in_deg[v] += 1
    if any(d == 0 for d in in_deg):
        return False
    undir = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            undir[u].add(v)
            undir[v].add(u)
    for a in range(n):
        for b in range(a + 1, n):
            if b in undir[a]:
                continue
            for c in range(b + 1, n):
                if c not in undir[a] and c not in undir[b]:
                    return False
    return True

def random_b4_c4_instance(nK, rng, mode="general"):
    n = 4 + nK
    adj = [set() for _ in range(n)]
    for i in range(4):
        adj[i].add((i + 1) % 4)
    z0 = 4
    if mode == "ub2":
        z0_B = {0, 1}
    elif mode == "ub1":
        z0_B = {0, 1, 2}
    elif mode == "ub0":
        z0_B = {0, 1, 2, 3}
    else:
        z0_B = {rng.choice([0, 2]), rng.choice([1, 3])}
        for b in range(4):
            if rng.random() < 0.3:
                z0_B.add(b)
    for b in z0_B:
        adj[z0].add(b)
    U_B = set(range(4)) - z0_B

    KP = list(range(5, n))
    R0 = [KP[0]]
    AK = []
    S0 = []
    for v in KP[1:]:
        r = rng.random()
        if r < 0.25:
            AK.append(v)
        elif r < 0.55:
            R0.append(v)
        else:
            S0.append(v)
    for v in AK:
        adj[z0].add(v)
        if rng.random() < 0.1:
            adj[v].add(z0)
    for v in R0:
        adj[v].add(z0)

    S0_UB = S0 + list(U_B)
    for i in range(len(S0_UB)):
        for j in range(i + 1, len(S0_UB)):
            u, v = S0_UB[i], S0_UB[j]
            if u < 4 and v < 4:
                continue
            r = rng.random()
            if r < 0.48:
                adj[u].add(v)
            elif r < 0.96:
                adj[v].add(u)
            else:
                adj[u].add(v)
                adj[v].add(u)

    in_z0 = {v for v in KP if z0 in adj[v]}
    for v in KP:
        for b in range(4):
            if v in S0 and b in U_B:
                continue
            if v in in_z0 and b in {0, 2}:
                if rng.random() < 0.65:
                    adj[v].add(b)
            else:
                r = rng.random()
                if r < 0.35:
                    adj[v].add(b)
                elif r < 0.70:
                    adj[b].add(v)
                elif r < 0.75:
                    adj[v].add(b)
                    adj[b].add(v)
        if v in in_z0 and not (adj[v] & {0, 2}):
            adj[v].add(rng.choice([0, 2]))

    for i in range(len(KP)):
        for j in range(i + 1, len(KP)):
            u, v = KP[i], KP[j]
            if u in S0 and v in S0:
                continue
            r = rng.random()
            if r < 0.4:
                adj[u].add(v)
            elif r < 0.8:
                adj[v].add(u)
            elif r < 0.85:
                adj[u].add(v)
                adj[v].add(u)

    for _ in range(5):
        undir = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                undir[u].add(v)
                undir[v].add(u)
        fixed = True
        for a in range(n):
            for b in range(a + 1, n):
                if b in undir[a]:
                    continue
                for c in range(b + 1, n):
                    if c not in undir[a] and c not in undir[b]:
                        fixed = False
                        for x, y in [(a, b), (a, c), (b, c)]:
                            if x < 4 and y < 4:
                                continue
                            if x == z0 or y == z0:
                                continue
                            if x in {0, 2} and y in in_z0:
                                adj[y].add(x)
                            elif y in {0, 2} and x in in_z0:
                                adj[x].add(y)
                            else:
                                adj[x].add(y)
                            undir[x].add(y)
                            undir[y].add(x)
                            break
        if fixed:
            break

    if not check_alpha2_and_sf(n, adj):
        return None
    out1_I0 = {0, 1, 2, 3} | adj[0] | adj[2]
    out2_I0 = set(out1_I0)
    for w in out1_I0:
        out2_I0 |= adj[w]
    if z0 in out2_I0:
        return None
    return n, adj, z0

def mwu_adversary(n, adj, z0, steps=120):
    qks, out1 = get_all_qks_alpha2(n, adj)
    P = [v for v in range(n) if v != z0]
    av_qks = [q for q in qks if z0 not in q]
    hit_qks = [q for q in qks if z0 in q]
    assert av_qks, "Lemma 3.3 guarantees at least one z0-avoiding QK!"

    p = {v: 1.0 for v in P}
    best_ratio = 2.0
    best_p = None
    eta = 0.25
    for _ in range(steps):
        tot = sum(p.values())
        best_av_val = -1.0
        best_av_q = None
        for q in av_qks:
            cov = set()
            for u in q:
                cov |= out1[u]
            val = sum(p[v] for v in cov if v != z0)
            if val > best_av_val:
                best_av_val = val
                best_av_q = q
        best_hit_val = -1.0
        best_hit_q = None
        for q in hit_qks:
            cov = set()
            for u in q:
                cov |= out1[u]
            val = sum(p[v] for v in cov if v != z0)
            if val > best_hit_val:
                best_hit_val = val
                best_hit_q = q
        if best_hit_val > best_av_val:
            mix_val = 0.5 * (best_av_val + best_hit_val)
            ratio = mix_val / tot
            cov_av = set().union(*(out1[u] for u in best_av_q))
            cov_hit = set().union(*(out1[u] for u in best_hit_q))
            for v in P:
                c = 0.5 * (1 if v in cov_av else 0) + 0.5 * (1 if v in cov_hit else 0)
                p[v] *= (1.0 - eta * c)
        else:
            ratio = best_av_val / tot
            cov_av = set().union(*(out1[u] for u in best_av_q))
            for v in P:
                if v in cov_av:
                    p[v] *= (1.0 - eta)
        if ratio < best_ratio:
            best_ratio = ratio
            best_p = dict(p)
        s = sum(p.values())
        for v in P:
            p[v] /= s
    return best_ratio, best_p, len(av_qks), len(hit_qks)

if __name__ == "__main__":
    verify_cor2e1_witness(6)
    verify_cor2e1_witness(9)

    rng = random.Random(242)
    tested = 0
    min_ratio = 2.0
    worst = None
    for nK in [4, 5, 6, 7, 8]:
        for mode in ["ub0", "ub1", "ub2", "general"]:
            for _ in range(40):
                inst = random_b4_c4_instance(nK, rng, mode=mode)
                if inst is None:
                    continue
                n, adj, z0 = inst
                tested += 1
                ratio, bp, nav, nhit = mwu_adversary(n, adj, z0)
                if ratio < min_ratio:
                    min_ratio = ratio
                    worst = (n, adj, z0, ratio, bp, nav, nhit)
    print(f"[Target 2 MWU] Tested {tested} valid |B|=4 alpha<=2 C4-proxy instances; min M-safe ratio = {min_ratio:.6f}")
    if worst:
        n, adj, z0, ratio, bp, nav, nhit = worst
        print(f"  Tightest: n={n}, ratio={ratio:.6f}, |av_qks|={nav}, |hit_qks|={nhit}")
        # Check best_av alone on worst
        qks, out1 = get_all_qks_alpha2(n, adj)
        av_qks = [q for q in qks if z0 not in q]
        hit_qks = [q for q in qks if z0 in q]
        tot = sum(bp.values())
        bav = max(sum(bp[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in av_qks) / tot
        bhit = max((sum(bp[v] for v in set().union(*(out1[u] for u in q)) if v != z0) for q in hit_qks), default=0.0) / tot
        print(f"  On tightest: best_av={bav:.4f}, best_hit={bhit:.4f}")
