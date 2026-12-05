import itertools
from fractions import Fraction

def is_sc(n, out):
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in out[u]:
                if v not in vis:
                    vis.add(v); q.append(v)
        if len(vis) != n:
            return False
    return True

def all_qks(n, out):
    adj = [0]*n
    r2 = [0]*n
    for u in range(n):
        adj[u] |= (1 << u)
        r2[u] |= (1 << u)
        for v in out[u]:
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
            r2[u] |= (1 << v)
            for w in out[v]:
                r2[u] |= (1 << w)
    all_mask = (1 << n) - 1
    qks = []
    def bt2(v, cur, forb, cov):
        if v == n:
            if cov == all_mask:
                qks.append(cur)
            return
        bt2(v + 1, cur, forb, cov)
        if not ((forb >> v) & 1):
            bt2(v + 1, cur | (1 << v), forb | adj[v], cov | r2[v])
    bt2(0, 0, 0, 0)
    return qks

def check_upgraded_thm21(n, out, K, qks):
    K_mask = sum(1 << k for k in K)
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]:
            in_adj[v].add(u)
    leaf_by_k = {k: [] for k in K}
    for q in qks:
        inter = q & K_mask
        if inter and (inter & (inter - 1)) == 0:
            k = inter.bit_length() - 1
            leaf_by_k[k].append(q)
    def info(B):
        B_set = [v for v in range(n) if (B >> v) & 1]
        Np = set(B_set)
        Ncl = set(B_set)
        for u in B_set:
            Np |= out[u]
            Ncl |= out[u] | in_adj[u]
        F = set(range(n)) - set(K) - Ncl
        return B_set, Np, Ncl, F

    any_sealed = False
    sealed_details = []
    for r in K:
        others = [k for k in K if k != r]
        infos = {j: [(B, *info(B)) for B in leaf_by_k[j]] for j in others}
        A_r = in_adj[r]
        for b0 in infos[others[0]]:
            for b1 in infos[others[1]]:
                if b0[0] & b1[0]: continue
                for b2 in infos[others[2]]:
                    if (b0[0] & b2[0]) or (b1[0] & b2[0]): continue
                    triple = [b0, b1, b2]
                    kr_cov = Fraction(0)
                    for B, B_set, Np, Ncl, F in triple:
                        if any(u in A_r for u in B_set):
                            kr_cov += 1
                        else:
                            for x in F:
                                Nin_Fx = {x} | (in_adj[x] & F)
                                if Nin_Fx <= A_r:
                                    kr_cov += Fraction(1, 2)
                                    break
                    if kr_cov < 1:
                        continue
                    ok_all = True
                    max_blocked_0cov = 0
                    used_rhb = False
                    for v in range(n):
                        if v in K: continue
                        cov = Fraction(0)
                        blocked_cnt = 0
                        covered_cnt = 0
                        for B, B_set, Np, Ncl, F in triple:
                            if v in Np:
                                cov += 1; covered_cnt += 1
                            elif v in F:
                                cov += Fraction(1, 2)
                            else:
                                blocked_cnt += 1
                                for x in F:
                                    Nin_Fx = {x} | (in_adj[x] & F)
                                    if Nin_Fx <= in_adj[v]:
                                        cov += Fraction(1, 2)
                                        used_rhb = True
                                        break
                        if covered_cnt == 0 and blocked_cnt > max_blocked_0cov:
                            max_blocked_0cov = blocked_cnt
                        if cov < 1:
                            ok_all = False
                            break
                    if ok_all:
                        any_sealed = True
                        sealed_details.append((r, [t[0] for t in triple], max_blocked_0cov, used_rhb))
                        break
                if any_sealed: break
            if any_sealed: break
    return any_sealed, sealed_details, {k: len(leaf_by_k[k]) for k in K}

def build_test_k4():
    n = 8
    out = [set() for _ in range(n)]
    for i in range(4):
        out[4+i].add(i)
        for j in range(4):
            if j != i: out[i].add(4+j)
    for u, v in [(4,5),(5,6),(6,7),(7,4),(4,6),(5,7)]:
        out[u].add(v)
    qks = all_qks(n, out)
    sp = [q for q in qks if (q & 0b1111) == 0]
    sealed, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
    print(f"8v base: SC={is_sc(n, out)}, QKs={len(qks)}, SP={len(sp)}, leaves={lcnt}, Thm2.1'_sealed={sealed}")

    n = 12
    out = [set() for _ in range(n)]
    for i in range(4):
        out[4+i].add(i)
        out[i].add(8+i)
        out[4+i].add(8+i)
        for j in range(4):
            if j != i:
                out[i].add(4+j)
                out[8+i].add(j)
    for u, v in [(4,5),(5,6),(6,7),(7,4),(4,6),(5,7)]:
        out[u].add(v)
    for u, v in [(8,9),(9,10),(10,11),(11,8),(8,10),(9,11)]:
        out[u].add(v)
    qks = all_qks(n, out)
    sp = [q for q in qks if (q & 0b1111) == 0]
    sealed, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
    print(f"12v test: SC={is_sc(n, out)}, QKs={len(qks)}, SP={len(sp)}, leaves={lcnt}, Thm2.1'_sealed={sealed}")
    if sp:
        print("  Example SP:", [[v for v in range(n) if (q>>v)&1] for q in sp[:5]])

build_test_k4()
