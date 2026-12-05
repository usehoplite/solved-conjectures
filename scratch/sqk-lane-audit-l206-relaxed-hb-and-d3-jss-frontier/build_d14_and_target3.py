from fractions import Fraction

def is_sc(n, out):
    for s in range(n):
        vis = {s}; q = [s]
        while q:
            u = q.pop()
            for v in out[u]:
                if v not in vis: vis.add(v); q.append(v)
        if len(vis) != n: return False
    return True

def all_qks(n, out):
    adj = [0]*n; r2 = [0]*n
    for u in range(n):
        adj[u] |= (1 << u); r2[u] |= (1 << u)
        for v in out[u]:
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            r2[u] |= (1 << v)
            for w in out[v]: r2[u] |= (1 << w)
    all_mask = (1 << n) - 1
    qks = []
    def bt(v, cur, forb, cov):
        if v == n:
            if cov == all_mask: qks.append(cur)
            return
        bt(v + 1, cur, forb, cov)
        if not ((forb >> v) & 1):
            bt(v + 1, cur | (1 << v), forb | adj[v], cov | r2[v])
    bt(0, 0, 0, 0)
    return qks

def count_sp(n, out, qks):
    all_mask = (1 << n) - 1
    np = []
    for q in qks:
        m = q
        for u in range(n):
            if (q >> u) & 1:
                for v in out[u]: m |= (1 << v)
        np.append(m)
    cnt = 0
    for i in range(len(qks)):
        for j in range(i + 1, len(qks)):
            if (qks[i] & qks[j]) == 0 and (np[i] | np[j]) == all_mask:
                cnt += 1
    return cnt

def check_upgraded_thm21(n, out, K, qks):
    K_mask = sum(1 << k for k in K)
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in out[u]: in_adj[v].add(u)
    leaf_by_k = {k: [] for k in K}
    for q in qks:
        inter = q & K_mask
        if inter and (inter & (inter - 1)) == 0:
            leaf_by_k[inter.bit_length() - 1].append(q)
    def info(B):
        B_set = [v for v in range(n) if (B >> v) & 1]
        Np = set(B_set); Ncl = set(B_set)
        for u in B_set:
            Np |= out[u]; Ncl |= out[u] | in_adj[u]
        F = set(range(n)) - set(K) - Ncl
        return B_set, Np, Ncl, F

    any_std = False
    any_up = False
    best_up_info = None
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
                    kr_std = sum(1 for B, Bs, Np, Ncl, F in triple if any(u in A_r for u in Bs))
                    kr_up = Fraction(kr_std)
                    for B, Bs, Np, Ncl, F in triple:
                        if not any(u in A_r for u in Bs):
                            for x in F:
                                if ({x} | (in_adj[x] & F)) <= A_r:
                                    kr_up += Fraction(1, 2); break
                    if kr_up < 1: continue
                    ok_std = (kr_std >= 1)
                    ok_up = True
                    max_b0c = 0
                    used_rhb = False
                    for v in range(n):
                        if v in K: continue
                        c_std = Fraction(0); c_up = Fraction(0)
                        bcnt = 0; ccnt = 0
                        for B, Bs, Np, Ncl, F in triple:
                            if v in Np:
                                c_std += 1; c_up += 1; ccnt += 1
                            elif v in F:
                                c_std += Fraction(1, 2); c_up += Fraction(1, 2)
                            else:
                                bcnt += 1
                                for x in F:
                                    if ({x} | (in_adj[x] & F)) <= in_adj[v]:
                                        c_up += Fraction(1, 2); used_rhb = True; break
                        if ccnt == 0 and bcnt > max_b0c: max_b0c = bcnt
                        if c_std < 1: ok_std = False
                        if c_up < 1: ok_up = False; break
                    if ok_std: any_std = True
                    if ok_up:
                        any_up = True
                        if best_up_info is None:
                            best_up_info = (r, [t[1] for t in triple], max_b0c, used_rhb)
    return any_std, any_up, best_up_info, {k: len(leaf_by_k[k]) for k in K}

def test_k4_constructions():
    n = 12
    out = [set() for _ in range(n)]
    for i in range(4):
        out[i].add(4 + i)     # k_i -> p_i
        out[4 + i].add(8 + i) # p_i -> t_i
        for j in range(4):
            if j != i:
                out[8 + i].add(j)     # t_i -> k_j
                out[j].add(8 + i)     # k_j -> t_i
                out[8 + i].add(8 + j) # T is a 4-clique
                out[4 + i].add(4 + j) # P is a 4-clique
    qks = all_qks(n, out)
    disj_k = [q for q in qks if (q & 0b1111) == 0]
    sp = count_sp(n, out, qks)
    std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
    print(f"12v K+P+T (P,T cliques, p_i->t_i): SC={is_sc(n, out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}, Std2.1={std}, Up2.1'={up}")
    if disj_k:
        print("  disjK:", [[v for v in range(n) if (q>>v)&1] for q in disj_k[:5]])

    for name, mode in [("13v_z_blocked", 0), ("15v_z_sealed_Up21", 1), ("15v_z_escapes_Up21", 2)]:
        n = 13 if mode == 0 else 15
        out = [set() for _ in range(n)]
        for i in range(4):
            out[i].add(4 + i)
            out[4 + i].add(8 + i)
            for j in range(4):
                if j != i:
                    out[8 + i].add(j)
                    out[j].add(8 + i)
                    out[8 + i].add(8 + j)
                    out[4 + i].add(4 + j)
        out[0].add(12)
        out[12].add(9); out[12].add(10); out[12].add(11)
        if mode >= 1:
            out[0].add(13); out[0].add(14)
            out[13].add(14); out[14].add(13)
            if mode == 1:
                out[13].add(12); out[14].add(12)
            else:
                out[13].add(8)
        qks = all_qks(n, out)
        disj_k = [q for q in qks if (q & 0b1111) == 0]
        sp = count_sp(n, out, qks)
        std, up, det, lcnt = check_upgraded_thm21(n, out, [0,1,2,3], qks)
        print(f"{name}: SC={is_sc(n, out)}, QKs={len(qks)}, disjK={len(disj_k)}, SP={sp}, leaves={lcnt}, Std2.1={std}, Up2.1'={up}")

if __name__ == "__main__":
    test_k4_constructions()
