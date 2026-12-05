import random
from fractions import Fraction

# Part A: Test Target 3.1 continuous-limit LP WITH Lemma 3.1 (R0-B_P-S0 coupling)!
# Remember Lemma 3.1:
#   For every r in R0:
#     - b0 -/-> r and b2 -/-> r
#     - r -> b0 OR r -> b2
#     - if r -> b0 then b1 -/-> r; if r -> b2 then b3 -/-> r
#     - Therefore R0 partitions into 3 subsets:
#       R_clean: P^-(r) = empty (0 deficit on B_P, in fact >= +0.5*p(b0 or b2)!)
#       R_b3:    P^-(r) = {b3}, r -> b0, r non-adj b2, and for all s in N^0_S(r), b2 ~ s!
#       R_b1:    P^-(r) = {b1}, r -> b2, r non-adj b0, and for all s in N^0_S(r), b0 ~ s!
# Let's test if {mu1(z0), nu_KP, nu_S, nu_R, nu_AK, nu_Rb2, nu_Rb0} (with heavy-M-safe weights!)
# ALWAYS has max >= 0 in the continuous limit!

def test_target31_continuous():
    rng = random.Random(23031)
    min_best = 1e9
    worst = None
    for _ in range(100000):
        # Choose b0, b1, b2, b3 weights with sum aB < 0.5
        aB = rng.uniform(0.0, 0.499)
        w = [rng.random() for _ in range(4)]
        sw = sum(w)
        b0, b1, b2, b3 = [aB * x / sw for x in w]
        # Choose j in {0, 1} so p(I_j) >= p(I_{1-j})!
        # WLOG j = 0 so b0 + b2 >= b1 + b3:
        if b1 + b3 > b0 + b2:
            b0, b1, b2, b3 = b1, b2, b3, b0

        rem = 1.0 - aB
        u1, u2 = sorted([rng.random(), rng.random()])
        aK = rem * u1
        r = rem * (u2 - u1)
        s = rem * (1.0 - u2)
        if r < 1e-6 or s < 1e-6: continue

        # Partition R into R_clean, R_b3, R_b1 (worst case: put all in R_b3 or R_b1)
        # Let's sample fractions c_cl, c_3, c_1 summing to 1:
        x1, x2 = sorted([rng.random(), rng.random()])
        c_cl, c_3, c_1 = x1, x2 - x1, 1.0 - x2
        r_cl, r_3, r_1 = r * c_cl, r * c_3, r * c_1

        # Between R and S:
        fNE = rng.uniform(0.0, 1.0)
        fSR = rng.uniform(0.0, 1.0 - fNE)
        fRS = 1.0 - fNE - fSR
        gSR = fSR + 0.5 * fNE
        gRS = fRS + 0.5 * fNE

        # Between AK and R, AK and S:
        gAK_R = rng.random(); gR_AK = 1.0 - gAK_R
        gAK_S = rng.random(); gS_AK = 1.0 - gAK_S

        # On B_P:
        # For R_cl: r -> b0 or b2, no B -> r => surplus on B_P >= +0.5 * min(b0, b2) >= 0!
        # For R_b3: r -> b0, b3 -> r, r non-adj b2, b1 not-> r => surplus of I_r on B_P >= 0.5*(b0 - b3)!
        #   AND Q = {r, b2} covers {b0, b2, b3} (surplus on B_P >= 0.5*(b0+b2+b3 - b1))!
        #   AND for every s in N^0_S(r), either b2 -> s (fraction alpha2) or s -> b2 (1 - alpha2)!
        # For R_b1: r -> b2, b1 -> r, r non-adj b0, b3 not-> r => surplus of I_r on B_P >= 0.5*(b2 - b1)!
        #   AND Q = {r, b0} covers {b0, b1, b2} (surplus on B_P >= 0.5*(b0+b1+b2 - b3))!
        alpha2 = rng.random() # frac of S with b2 -> s
        alpha0 = rng.random() # frac of S with b0 -> s

        # 1. mu1(z0): covers 100% A_B, A_K; >=50% S; fSR of R
        phi_mu1 = 0.5 * aB + 0.5 * aK + (fSR - 0.5) * r

        # 2. nu_R (using I_r):
        # On B_P:
        #   r_cl gives >= 0
        #   r_3  gives >= 0.5*(b0 - b3)
        #   r_1  gives >= 0.5*(b2 - b1)
        bp_nuR = (r_3 * 0.5 * (b0 - b3) + r_1 * 0.5 * (b2 - b1)) / r
        phi_nuR = bp_nuR + (gR_AK - 0.5) * aK + (gRS - 0.5) * s

        # 3. nu_R_pair (using I_r on R_cl, {r, b2} on R_b3, {r, b0} on R_b1):
        # Note: if b2 in M or b0 in M, wait: b2, b0 are in B_P <= P, so b2, b0 NOT in M!!
        # (If p(b2) == 0, we don't care about b2 in B_P; wait: if b2 in M, we just mix 0.5 with mu1(z0)!)
        # On B_P:
        #   r_cl: >= 0
        #   r_3 ({r, b2}): covers b0, b2, b3 => 0.5*(b0 + b2 + b3 - b1)
        #   r_1 ({r, b0}): covers b0, b1, b2 => 0.5*(b0 + b1 + b2 - b3)
        # On S: {r, b2} covers fRS + alpha2 * fNE of S (conservative: at least fRS + alpha2 * fNE)
        # On R: r covers >= 0.5 of R (if R is semicomplete; wait: R_b3 U R_b1 might have non-edges?
        #   Wait: r in R_b3 is non-adj b2, so if r1, r2 in R_b3, {r1, r2, b2} => r1 ~ r2! So R_b3 IS semicomplete!
        #   And R_b1 IS semicomplete!)
        # On AK: conservative -0.5 * aK
        bp_pair = (r_3 * 0.5 * (b0 + b2 + b3 - b1) + r_1 * 0.5 * (b0 + b1 + b2 - b3)) / r
        s_pair = ((r_cl * gRS + r_3 * (fRS + alpha2 * fNE) + r_1 * (fRS + alpha0 * fNE)) / r - 0.5) * s
        phi_nuR_pair = bp_pair - 0.5 * aK + s_pair

        # 4. nu_S (using I_s):
        # On B_P: s covers (1 - alpha2) of b2 (when r_3 > 0) and (1 - alpha0) of b0 (when r_1 > 0)!
        # Wait: even without assuming r_3 > 0, if b2 -> s has frac alpha2, then s -> b2 has frac >= 1 - alpha2 (when fNE > 0)!
        # Let's be conservative on b1, b3: -0.5*(b1 + b3), and on b2: ((1-alpha2) - 0.5)*b2 if fNE>0 else -0.5*b2
        bp_nuS = -0.5 * (b1 + b3) + ((1.0 - alpha2) - 0.5) * b2 + ((1.0 - alpha0) - 0.5) * b0
        phi_nuS = bp_nuS + (gS_AK - 0.5) * aK + (gSR - 0.5) * r

        # 5. nu_KP (weighted average of AK, R, S):
        # On B_P: AK loses <= 0.5*aB, S gives bp_nuS, R gives bp_nuR!
        phi_nuKP = (-0.5 * aB * aK + bp_nuR * r + bp_nuS * s) / (aK + r + s)

        # 6. nu_AK:
        phi_nuAK = -0.5 * aB + (gAK_R - 0.5) * r + (gAK_S - 0.5) * s

        best_nu = max(phi_nuR, phi_nuR_pair, phi_nuS, phi_nuKP, phi_nuAK)
        best_mix = max(best_nu, 0.5 * phi_mu1 + 0.5 * best_nu)
        if best_mix < min_best:
            min_best = best_mix
            worst = (aB, b0, b1, b2, b3, aK, r, s, c_cl, c_3, c_1, fSR, fRS, fNE, alpha2, alpha0, phi_mu1, phi_nuR, phi_nuR_pair, phi_nuS, phi_nuKP)
    print(f"[Target 3.1 continuous WITH Lemma 3.1] min_best = {min_best:.6f}")
    if worst and min_best < 0:
        aB, b0, b1, b2, b3, aK, r, s, c_cl, c_3, c_1, fSR, fRS, fNE, a2, a0, pm, pr, prp, ps, pkp = worst
        print(f"  aB={aB:.3f} (b={b0:.2f},{b1:.2f},{b2:.2f},{b3:.2f}) aK={aK:.3f} r={r:.3f} s={s:.3f}")
        print(f"  R_split=({c_cl:.2f},{c_3:.2f},{c_1:.2f}) fSR={fSR:.3f} fRS={fRS:.3f} fNE={fNE:.3f} a2={a2:.2f} a0={a0:.2f}")
        print(f"  mu1={pm:.4f} nuR={pr:.4f} nuR_pair={prp:.4f} nuS={ps:.4f} nuKP={pkp:.4f}")

# Part B: Test Target 3.2 (|B|=4, alpha(D)<=2, M-king-only proxies) on random exact instances!
def test_target32_mking_only():
    rng = random.Random(23032)
    tested = 0
    closed = 0
    for _ in range(5000):
        n = rng.randint(6, 10)
        adj = [set() for _ in range(n)]
        # Build random alpha(D) <= 2 digraph with B = {0,1,2,3}, K = {4..n-1}
        for i in range(n):
            for j in range(i+1, n):
                rv = rng.random()
                if rv < 0.15:
                    pass # non-edge
                elif rv < 0.55:
                    adj[i].add(j)
                elif rv < 0.95:
                    adj[j].add(i)
                else:
                    adj[i].add(j); adj[j].add(i)
        # Check alpha <= 2 and source-free
        indep3 = False
        for i in range(n):
            for j in range(i+1, n):
                if j in adj[i] or i in adj[j]: continue
                for k in range(j+1, n):
                    if k in adj[i] or i in adj[k] or k in adj[j] or j in adj[k]: continue
                    indep3 = True; break
                if indep3: break
            if indep3: break
        if indep3: continue
        indeg = [0]*n
        for u in range(n):
            for v in adj[u]: indeg[v] += 1
        if any(d == 0 for d in indeg): continue

        def n2(Sset):
            c1 = set(Sset)
            for u in Sset: c1.update(adj[u])
            c2 = set(c1)
            for u in c1: c2.update(adj[u])
            return c2
        K = [v for v in range(n) if len(n2({v})) == n]
        B = [v for v in range(n) if v not in K]
        if len(B) != 4 or len(K) < 1: continue

        # Choose P, M disjoint such that B_P != empty and EVERY king proxy of B_P is in M!
        B_P = [b for b in B if rng.random() < 0.7]
        if not B_P: B_P = [B[0]]
        # Kings pointing to any b in B_P MUST be in M (or outside P)!
        M_req = {k for k in K if any(b in adj[k] for b in B_P)}
        if not M_req: continue
        K_free = [k for k in K if k not in M_req]
        K_P = [k for k in K_free if rng.random() < 0.5]
        P = set(B_P) | set(K_P)
        M = set(M_req) | {v for v in range(n) if v not in P and rng.random() < 0.5}

        # Generate adversarial weights (heavy M!)
        p = {v: Fraction(rng.randint(1, 20)) for v in P}
        m = {v: Fraction(rng.randint(50, 200)) for v in M}
        pP = sum(p.values())
        mM = sum(m.values())

        # Collect all QKs of size <= 2
        qks = []
        for u in range(n):
            if len(n2({u})) == n: qks.append(frozenset([u]))
        for i in range(n):
            for j in range(i+1, n):
                if j not in adj[i] and i not in adj[j]:
                    if len(n2({i, j})) == n: qks.append(frozenset([i, j]))

        # Check simple 50/50 M-safe pairs: 0.5 * Q_a + 0.5 * Q_b with (Q_a cap Q_b cap M) == empty!
        def cov_p(Q):
            c1 = set(Q)
            for u in Q: c1.update(adj[u])
            return sum(p[v] for v in P if v in c1)

        ok = False
        # First check any single QK with Q cap M == empty:
        for Q in qks:
            if not (Q & M) and cov_p(Q) >= pP / 2:
                ok = True; break
        if not ok:
            # Check 50/50 M-safe pairs (Qa, Qb) with (Qa cap Qb cap M) == empty:
            for i in range(len(qks)):
                for j in range(i, len(qks)):
                    if not (qks[i] & qks[j] & M):
                        if (cov_p(qks[i]) + cov_p(qks[j])) >= pP:
                            ok = True; break
                if ok: break
        tested += 1
        if ok: closed += 1
    print(f"[Target 3.2 |B|=4 alpha<=2 M-king-only] 50/50 M-safe pair closed: {closed}/{tested}")

test_target31_continuous()
test_target32_mking_only()
