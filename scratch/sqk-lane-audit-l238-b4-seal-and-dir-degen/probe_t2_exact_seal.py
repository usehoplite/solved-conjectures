from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf, mwu_adversary, random_b4_c4_instance
from probe_t2_proof_structure import build_hostile_b4_families
from probe_t2_adversarial_sliver import build_hostile_r0_s0_graph

def is_qk(n, adj, Q):
    for u in Q:
        if adj[u] & Q:
            return False
    c1 = set(Q)
    for u in Q: c1 |= adj[u]
    c2 = set(c1)
    for u in c1: c2 |= adj[u]
    return len(c2) == n

def best_semicomplete_king(verts, adj, p):
    # Given verts inducing a semicomplete subdigraph, return vertex maximizing (p(N+[v] cap verts), |N+[v] cap verts|)
    Vset = set(verts)
    best = None
    best_key = None
    for v in verts:
        cov = (adj[v] & Vset) | {v}
        key = (sum(p.get(x, Fraction(0)) for x in cov), len(cov))
        if best_key is None or key > best_key:
            best_key = key
            best = v
    return best

def provable_qks(n, adj, z0, p):
    """
    Construct ONLY QKs whose QK status is 100% provable by elementary closed-form lemmas:
    1. Q0 = {z0} or {z0, s*} (s* weighted-best king of semicomplete D[S]), when it is a QK.
    2. Every z0-avoiding B-covering QK (from Thm 3.5: I1 if QK, or Q*_y).
    3. For every v in P: S(v) = {u in V : u non-adj v} is semicomplete!
       If z0 not in S(v) (i.e. v adj z0): s_v = best king of D[S(v)] -> I(v) = {v} or {v, s_v}.
       If z0 in S(v) (i.e. v in S): S(v)\{z0} is semicomplete, or just {v} if QK!
       Check which of these elementary I(v) are QKs of D!
    4. Also check {r, w} for r in N-(z0) and w in S(r) (non-adj to r, avoiding z0).
    """
    P = [v for v in range(n) if v != z0]
    A = adj[z0]
    R = {v for v in P if z0 in adj[v] and v not in A}
    S = [v for v in P if v not in A and v not in R]

    cands = set()
    # 1. Q0
    if not S:
        q0 = frozenset([z0])
    else:
        s_star = best_semicomplete_king(S, adj, p)
        q0 = frozenset([z0, s_star])
    if is_qk(n, adj, q0):
        cands.add(q0)

    # 2. Singleton QKs in P
    for v in P:
        q = frozenset([v])
        if is_qk(n, adj, q):
            cands.add(q)

    # 3. For each v in P, {v, s_v} where s_v is weighted-best king of D[S(v) \ {z0}]
    for v in P:
        Sv = [u for u in P if u != v and u not in adj[v] and v not in adj[u]]
        if Sv:
            sv = best_semicomplete_king(Sv, adj, p)
            q = frozenset([v, sv])
            if is_qk(n, adj, q):
                cands.add(q)

    # 4. Also {z0, s} for all kings s of D[S] (still elementary: S is semicomplete)
    if S:
        for s in S:
            q = frozenset([z0, s])
            if is_qk(n, adj, q):
                cands.add(q)

    return cands

def check_instance(name, n, adj, z0, p):
    tot = sum(p.values())
    out1 = [adj[u] | {u} for u in range(n)]
    def cv(q):
        c = set().union(*(out1[u] for u in q))
        return sum(p[v] for v in c if v != z0)

    cands = provable_qks(n, adj, z0, p)
    av = [q for q in cands if z0 not in q]
    hit = [q for q in cands if z0 in q]
    if not av:
        return False, Fraction(0), "no_av"
    bav = max(cv(q) for q in av)
    bhit = max((cv(q) for q in hit), default=Fraction(-1))
    ms = max(bav, (bav + bhit) / 2)
    return ms >= tot / 2, ms / tot, (bav / tot, bhit / tot)

def main():
    fails = 0
    tested = 0
    min_r = Fraction(2, 1)

    # 1. Explicit hostile families
    for name, n, adj, z0 in build_hostile_b4_families():
        ratio, bp, _, _ = mwu_adversary(n, adj, z0, steps=150)
        p = {v: Fraction(max(1, int(round(bp[v] * 1000)))) for v in range(n) if v != z0}
        ok, r, info = check_instance(name, n, adj, z0, p)
        tested += 1
        if r < min_r: min_r = r
        if not ok:
            fails += 1
            print(f"FAIL {name}: r={r}, info={info}")

    # 2. R_mR_S_mS grid
    for mR, mS in [(3, 3), (3, 7), (7, 7)]:
        for ub in [0, 1, 2]:
            for mode in ["S0->R0", "R0->S0", "half"]:
                n, adj, z0, R0, S0 = build_hostile_r0_s0_graph(mR, mS, ub, mode)
                for (wB, wR, wS) in [(4, 0, 7), (2, 0, 5), (1, 1, 1), (0, 1, 1), (1, 3, 5), (3, 5, 1), (2, 4, 5)]:
                    p = {}
                    for b in range(4): p[b] = Fraction(wB, 4)
                    for r in R0: p[r] = Fraction(wR, len(R0))
                    for s in S0: p[s] = Fraction(wS, len(S0))
                    ok, r, info = check_instance(f"R{mR}_S{mS}_ub{ub}_{mode}", n, adj, z0, p)
                    tested += 1
                    if r < min_r: min_r = r
                    if not ok:
                        fails += 1
                        print(f"FAIL R{mR}_S{mS}_ub{ub}_{mode} w={(wB,wR,wS)}: r={r}, info={info}")

    # 3. 1000 random hostile B4-C4 instances with MWU weights
    rng = random.Random(242001)
    for nK in [4, 5, 6, 7, 8]:
        for mode in ["ub0", "ub1", "ub2", "general"]:
            for _ in range(55):
                inst = random_b4_c4_instance(nK, rng, mode=mode)
                if inst is None: continue
                n, adj, z0 = inst
                ratio, bp, _, _ = mwu_adversary(n, adj, z0, steps=80)
                p = {v: Fraction(max(1, int(round(bp[v] * 1000)))) for v in range(n) if v != z0}
                ok, r, info = check_instance("rand", n, adj, z0, p)
                tested += 1
                if r < min_r: min_r = r
                if not ok:
                    fails += 1
                    if fails <= 3:
                        print(f"FAIL rand n={n}: r={r}, info={info}")

    print(f"[Elementary provable QK pool] tested={tested}, fails={fails}, min_ratio={float(min_r):.6f} ({min_r})")

if __name__ == "__main__":
    main()
