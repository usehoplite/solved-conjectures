from fractions import Fraction
import random
from probe_t2 import get_all_qks_alpha2, check_alpha2_and_sf, mwu_adversary, random_b4_c4_instance

def analyze_b4_instance(n, adj, z0, p):
    """
    Given valid |B|=4, alpha<=2 C4-proxy-cycle D with B={0,1,2,3}, z0 blocking I0={0,2},
    and weights p on P = V \ {z0}, check Regimes (a)-(i) and find exact best_av, best_hit!
    """
    B = {0, 1, 2, 3}
    KP = set(range(n)) - B - {z0}
    AK = {v for v in KP if v in adj[z0]}
    R0 = {v for v in KP if z0 in adj[v] and v not in AK}
    S0 = KP - AK - R0
    U_B = B - adj[z0]
    P = B | KP

    tot = sum(p[v] for v in P)
    pB = sum(p[v] for v in B)
    pKP = sum(p[v] for v in KP)
    pAK = sum(p[v] for v in AK)
    pR0 = sum(p[v] for v in R0)
    pS0 = sum(p[v] for v in S0)

    qks, out1 = get_all_qks_alpha2(n, adj)
    av_qks = [q for q in qks if z0 not in q]
    hit_qks = [q for q in qks if z0 in q]

    def cov_val(q):
        c = set()
        for u in q:
            c |= out1[u]
        return sum(p[v] for v in c if v != z0)

    best_av_q = max(av_qks, key=cov_val)
    best_av = cov_val(best_av_q)
    if hit_qks:
        best_hit_q = max(hit_qks, key=cov_val)
        best_hit = cov_val(best_hit_q)
    else:
        best_hit_q = None
        best_hit = Fraction(-1)

    # Check Theorem 3.5: find y in KP with N-(y) cap B == empty (either z1!=z0 or y in N-(z0))
    out1_I1 = B | adj[1] | adj[3]
    out2_I1 = set(out1_I1)
    for w in out1_I1:
        out2_I1 |= adj[w]
    I1_is_qk = (len(out2_I1) == n)

    # Find z0-avoiding B-covering QKs (like Q*_y or I1)
    b_cov_av = [q for q in av_qks if B.issubset(set().union(*(out1[u] for u in q)))]

    # Check which simple regimes hold:
    regimes = []
    if pB >= tot / 2:
        regimes.append("a:p(B)>=p(P)/2")
    if pAK >= pKP / 2:
        regimes.append("b:p(AK)>=p(KP)/2")
    if len(U_B) == 0 and pAK >= pR0:
        regimes.append("c:z0->B & p(AK)>=p(R0)")
    # Check if there is y in KP with N-(y) cap B == empty and R0 U S0 <= N+[y]
    Y_cand = [v for v in KP if not any(v in adj[b] for b in B)]
    for y in Y_cand:
        if (R0 | S0).issubset(out1[y]):
            regimes.append("d:R0US0<=N+[y]")
            break
    # Regime (e): pure z0-avoiding QK covers >= 1/2 p(P)
    if best_av >= tot / 2:
        regimes.append("e:best_av>=1/2")
    # Regime (f)-(i): check if a 50/50 mix of a B-covering av QK and a hit QK works
    if b_cov_av and hit_qks:
        best_bcov = max(cov_val(q) for q in b_cov_av)
        if best_bcov + best_hit >= tot:
            regimes.append("f-i:Bcov_av+hit>=tot")

    # Also check: does {z0} or {z0, s*} (s* in S0 U U_B) ALWAYS exist as a hit_qk?
    # Wait: what if hit_qks is EMPTY?
    m_safe_val = max(best_av, (best_av + best_hit) / 2)
    return {
        "tot": tot, "pB": pB, "pAK": pAK, "pR0": pR0, "pS0": pS0,
        "best_av": best_av, "best_hit": best_hit, "m_safe": m_safe_val,
        "best_av_q": best_av_q, "best_hit_q": best_hit_q,
        "regimes": regimes, "U_B": U_B, "I1_qk": I1_is_qk,
        "has_b_cov_av": bool(b_cov_av), "has_hit": bool(hit_qks),
        "AK": AK, "R0": R0, "S0": S0
    }

def main():
    rng = random.Random(24299)
    tested = 0
    no_a_to_d = 0
    no_e = 0
    no_hit = 0
    no_bcov_av = 0
    bcov_mix_fails = 0
    m_safe_fails = 0
    min_ratio = Fraction(2, 1)
    tightest = None

    for nK in [4, 5, 6, 7, 8]:
        for mode in ["ub0", "ub1", "ub2", "general"]:
            for _ in range(50):
                inst = random_b4_c4_instance(nK, rng, mode=mode)
                if inst is None:
                    continue
                n, adj, z0 = inst
                # Use MWU to get an adversarial weight vector, then round to exact positive integers!
                ratio, bp, nav, nhit = mwu_adversary(n, adj, z0, steps=80)
                p = {v: Fraction(max(1, int(round(bp[v] * 1000)))) for v in range(n) if v != z0}
                res = analyze_b4_instance(n, adj, z0, p)
                tested += 1
                if not any(r[0] in "abcd" for r in res["regimes"]):
                    no_a_to_d += 1
                if "e:best_av>=1/2" not in res["regimes"]:
                    no_e += 1
                    if "f-i:Bcov_av+hit>=tot" not in res["regimes"]:
                        bcov_mix_fails += 1
                        print(f"  [!] Escaped e AND Bcov+hit! n={n}, av={res['best_av']}/{res['tot']}, "
                              f"hit={res['best_hit']}/{res['tot']}, av_q={res['best_av_q']}, hit_q={res['best_hit_q']}")
                if not res["has_hit"]:
                    no_hit += 1
                if not res["has_b_cov_av"]:
                    no_bcov_av += 1
                r_exact = res["m_safe"] / res["tot"]
                if r_exact < min_ratio:
                    min_ratio = r_exact
                    tightest = (n, adj, z0, p, res)
                if r_exact < Fraction(1, 2):
                    m_safe_fails += 1

    print(f"Tested={tested}, outside (a)-(d)={no_a_to_d}, best_av<1/2={no_e}, "
          f"escaped(e & Bcov+hit)={bcov_mix_fails}, no_hit_qk={no_hit}, no_bcov_av={no_bcov_av}, "
          f"m_safe_fails={m_safe_fails}, min_ratio={float(min_ratio):.6f}")
    if tightest:
        n, adj, z0, p, res = tightest
        print(f"Tightest: n={n}, ratio={float(res['m_safe']/res['tot']):.6f}, "
              f"best_av={res['best_av']}/{res['tot']} ({res['best_av_q']}), "
              f"best_hit={res['best_hit']}/{res['tot']} ({res['best_hit_q']}), "
              f"U_B={res['U_B']}, AK={res['AK']}, R0={res['R0']}, S0={res['S0']}")

if __name__ == "__main__":
    main()
