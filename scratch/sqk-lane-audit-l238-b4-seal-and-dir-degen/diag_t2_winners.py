from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf, mwu_adversary, random_b4_c4_instance
from probe_t2_proof_structure import build_hostile_b4_families
from probe_t2_adversarial_sliver import build_hostile_r0_s0_graph
from probe_t2_exact_seal import is_qk, best_semicomplete_king

def classify_qk(q, B, z0, AK, R0, S0):
    tags = []
    for u in sorted(q):
        if u == z0: tags.append("z0")
        elif u in B: tags.append("B")
        elif u in AK: tags.append("AK")
        elif u in R0: tags.append("R0")
        elif u in S0: tags.append("S0")
    return "+".join(sorted(tags))

def test_regimes_exact():
    """
    Test a clean closed-form hierarchy of provable M-safe QKs on 600 adversarial instances
    strictly OUTSIDE Regimes (a)-(d):
      p(B) < 1/2 p(P), p(AK) < 1/2 p(KP), NOT (U_B=empty & p(AK)>=p(R0)), NOT (R0 U S0 <= N+[y])
    """
    rng = random.Random(242555)
    outside_ad = 0
    winner_counts = {}
    escapers_simple = 0

    instances = []
    for name, n, adj, z0 in build_hostile_b4_families():
        instances.append((name, n, adj, z0))
    for mR, mS in [(3, 3), (3, 7), (7, 7)]:
        for ub in [0, 1, 2]:
            for mode in ["S0->R0", "R0->S0", "half"]:
                n, adj, z0, R0, S0 = build_hostile_r0_s0_graph(mR, mS, ub, mode)
                instances.append((f"R{mR}_S{mS}_ub{ub}_{mode}", n, adj, z0))
    for nK in [5, 6, 7, 8]:
        for mode in ["ub0", "ub1", "ub2", "general"]:
            for _ in range(45):
                inst = random_b4_c4_instance(nK, rng, mode=mode)
                if inst is not None:
                    instances.append(("rand", *inst))

    for name, n, adj, z0 in instances:
        B = {0, 1, 2, 3}
        KP = set(range(n)) - B - {z0}
        AK = {v for v in KP if v in adj[z0]}
        R0 = {v for v in KP if z0 in adj[v] and v not in AK}
        S0 = KP - AK - R0
        U_B = B - adj[z0]
        out1 = [adj[u] | {u} for u in range(n)]

        # Adversarial MWU weights
        _, bp, _, _ = mwu_adversary(n, adj, z0, steps=100)
        p = {v: Fraction(max(1, int(round(bp[v] * 1000)))) for v in range(n) if v != z0}
        tot = sum(p.values())
        pB = sum(p[v] for v in B)
        pKP = sum(p[v] for v in KP)
        pAK = sum(p[v] for v in AK)
        pR0 = sum(p[v] for v in R0)

        # Check Regimes (a)-(d)
        if pB * 2 >= tot: continue
        if pAK * 2 >= pKP: continue
        if len(U_B) == 0 and pAK >= pR0: continue
        Y_cand = [v for v in KP if not any(v in adj[b] for b in B)]
        if any((R0 | S0).issubset(out1[y]) for y in Y_cand): continue

        outside_ad += 1
        qks, _ = get_all_qks_alpha2(n, adj)
        av = [q for q in qks if z0 not in q]
        hit = [q for q in qks if z0 in q]
        def cv(q):
            c = set().union(*(out1[u] for u in q))
            return sum(p[v] for v in c if v != z0)
        bav_q = max(av, key=cv)
        bav = cv(bav_q)
        if hit:
            bhit_q = max(hit, key=cv)
            bhit = cv(bhit_q)
        else:
            bhit_q, bhit = None, Fraction(-1)

        if bav * 2 >= tot:
            tag = f"PURE_AV({classify_qk(bav_q, B, z0, AK, R0, S0)})"
        else:
            tag = f"MIX({classify_qk(bav_q, B, z0, AK, R0, S0)} + {classify_qk(bhit_q, B, z0, AK, R0, S0)})"
        winner_counts[tag] = winner_counts.get(tag, 0) + 1

        # Check if Q0 = {z0, s*} (s* best king of S0 U U_B) is a QK when bav < tot/2!
        if bav * 2 < tot:
            S_all = list(S0 | U_B)
            q0 = frozenset([z0]) if not S_all else frozenset([z0, best_semicomplete_king(S_all, adj, p)])
            q0_ok = is_qk(n, adj, q0)
            print(f"  [bav < 1/2] {name:24s}: bav={float(bav/tot):.4f} ({classify_qk(bav_q,B,z0,AK,R0,S0)}), "
                  f"bhit={float(bhit/tot):.4f} ({classify_qk(bhit_q,B,z0,AK,R0,S0)}), "
                  f"mix={float((bav+bhit)/(2*tot)):.4f}, Q0_is_QK={q0_ok}")
            if not q0_ok or (bav + cv(q0)) < tot:
                escapers_simple += 1

    print(f"\nTotal strictly outside (a)-(d): {outside_ad}, escapers of (bav>=1/2 OR bav+Q0>=tot): {escapers_simple}")
    print("Winner distribution (top 12):")
    for k, v in sorted(winner_counts.items(), key=lambda x: -x[1])[:12]:
        print(f"  {k:30s}: {v}")

if __name__ == "__main__":
    test_regimes_exact()
