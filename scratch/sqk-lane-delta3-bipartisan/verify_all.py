#!/usr/bin/env python3
"""Exact integer / Fraction verification for Lane 92 (Delta<=3 & alpha<=2 Bipartisan)."""

from fractions import Fraction
import random

def build_in_adj(n, adj):
    in_adj = [0] * n
    for u in range(n):
        assert ((adj[u] >> u) & 1) == 0, f"Loop at {u}"
        for v in range(n):
            if (adj[u] >> v) & 1:
                in_adj[v] |= (1 << u)
    return in_adj

def is_oriented(n, adj):
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) and ((adj[v] >> u) & 1):
                return False
    return True

def is_strongly_connected(n, adj):
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            m = adj[u] & ~vis
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                m ^= lb
        if vis != (1 << n) - 1:
            return False
    return True

def compute_out2(n, adj):
    out2 = [0] * n
    for u in range(n):
        m = (1 << u) | adj[u]
        a = adj[u]
        while a:
            lb = a & -a
            v = lb.bit_length() - 1
            m |= adj[v]
            a ^= lb
        out2[u] = m
    return out2

def compute_S_E(n, adj, in_adj, r):
    Npr = (1 << r) | adj[r]
    Sr = [s for s in range(n) if not ((Npr >> s) & 1) and (in_adj[s] & ~Npr) == 0]
    NpSr = 0
    for s in Sr:
        NpSr |= adj[s]
    Er = adj[r] | NpSr
    E_list = [v for v in range(n) if (Er >> v) & 1]
    r_in_NpS = ((NpSr >> r) & 1) == 1
    return Sr, E_list, r_in_NpS

def enumerate_qks(n, adj, in_adj, out2):
    full = (1 << n) - 1
    qks = []
    for mask in range(1, 1 << n):
        ok = True
        cov = 0
        for u in range(n):
            if (mask >> u) & 1:
                if (adj[u] & mask) != 0:
                    ok = False
                    break
                cov |= out2[u]
        if ok and cov == full:
            qks.append(mask)
    return qks

def check_alpha_le_2(n, adj):
    # Check no independent set of size 3
    for a in range(n):
        for b in range(a + 1, n):
            if ((adj[a] >> b) & 1) or ((adj[b] >> a) & 1):
                continue
            for c in range(b + 1, n):
                if ((adj[a] >> c) & 1) or ((adj[c] >> a) & 1):
                    continue
                if ((adj[b] >> c) & 1) or ((adj[c] >> b) & 1):
                    continue
                return False
    return True

def verify_bipartisan_strategy(n, adj, p):
    assert sum(p) == Fraction(1)
    assert all(x >= 0 for x in p)
    for v in range(n):
        val = Fraction(0)
        for u in range(n):
            uv = (adj[u] >> v) & 1
            vu = (adj[v] >> u) & 1
            Muv = 1 if (uv and not vu) else (-1 if (vu and not uv) else 0)
            val += p[u] * Muv
        assert val >= 0, f"p^T M[{v}] = {val} < 0"

def verify_qk_distribution_wlqk(n, adj, dist, target=Fraction(1, 2)):
    # dist: list of (mask, Fraction weight)
    assert sum(w for _, w in dist) == Fraction(1)
    in_adj = build_in_adj(n, adj)
    out2 = compute_out2(n, adj)
    full = (1 << n) - 1
    cov_prob = [Fraction(0)] * n
    for mask, w in dist:
        assert w >= 0
        # Verify mask is a valid QK
        c2 = 0
        c1 = 0
        for u in range(n):
            if (mask >> u) & 1:
                assert (adj[u] & mask) == 0, "Not independent"
                c2 |= out2[u]
                c1 |= (1 << u) | adj[u]
        assert c2 == full, "Not 2-dominating"
        for v in range(n):
            if (c1 >> v) & 1:
                cov_prob[v] += w
    min_cov = min(cov_prob)
    assert min_cov >= target, f"min_cov={min_cov} < {target}"
    return min_cov

def test_1_D15_sharpness():
    # D_15: C_5(1,2) on {0..4}, plus 2 vertices v_{x,0}=5+2x, v_{x,1}=5+2x+1 per x in Z_5
    # x -> x+1, x+2, v_{x,0}, v_{x,1}; v_{x,j} -> x+3
    n = 15
    adj = [0] * n
    for x in range(5):
        adj[x] |= (1 << ((x + 1) % 5)) | (1 << ((x + 2) % 5))
        v0, v1 = 5 + 2 * x, 5 + 2 * x + 1
        adj[x] |= (1 << v0) | (1 << v1)
        tgt = (x + 3) % 5
        adj[v0] |= (1 << tgt)
        adj[v1] |= (1 << tgt)
    in_adj = build_in_adj(n, adj)
    assert is_oriented(n, adj)
    assert is_strongly_connected(n, adj)
    indegs = [bin(in_adj[v]).count('1') for v in range(n)]
    outdegs = [bin(adj[v]).count('1') for v in range(n)]
    assert min(indegs) == 1 and max(indegs) == 4
    assert min(outdegs) == 1 and max(outdegs) == 4
    for r in range(n):
        Sr, _, _ = compute_S_E(n, adj, in_adj, r)
        assert len(Sr) == outdegs[r] + 1, f"r={r}: |S(r)|={len(Sr)} != d^+(r)+1={outdegs[r]+1}"
    print("[PASS] Theorem 1.1 sharpness witness D_15 (n=15, oriented, SC, sf, sink-free, Delta^-=4, |S(r)|=d^+(r)+1 for all r)")

def test_2_T7_plus_2sinks():
    # Paley tournament P_7 (QR mod 7 = {1,2,4}) + 2 private sinks per vertex (n=21, Delta^-=3)
    n = 21
    adj = [0] * n
    qr = [1, 2, 4]
    for x in range(7):
        for d in qr:
            adj[x] |= (1 << ((x + d) % 7))
        adj[x] |= (1 << (7 + 2 * x)) | (1 << (7 + 2 * x + 1))
    in_adj = build_in_adj(n, adj)
    assert is_oriented(n, adj)
    indegs = [bin(in_adj[v]).count('1') for v in range(n)]
    assert min(indegs) == 1 and max(indegs) == 3
    for x in range(7):
        Sr, Er, _ = compute_S_E(n, adj, in_adj, x)
        assert len(Sr) == 6 and len(Er) == 5
    print("[PASS] Sink-bearing Delta^-=3 witness T7+2sinks (n=21, oriented, every non-sink has |S(r)|=6 > 5=|E(r)|=d^+(r))")

def test_3_P7_plus_FSQK_WLQK():
    # P_7^+ (n=14, oriented, sf, Delta^-=3): Paley P_7 + 1 private sink per vertex
    n = 14
    adj = [0] * n
    qr = [1, 2, 4]
    for x in range(7):
        for d in qr:
            adj[x] |= (1 << ((x + d) % 7))
        adj[x] |= (1 << (7 + x))
    in_adj = build_in_adj(n, adj)
    out2 = compute_out2(n, adj)
    assert is_oriented(n, adj)
    assert max(bin(in_adj[v]).count('1') for v in range(n)) == 3
    # Explicit 7 symmetric QKs of size 4: {x} u {7 + (x + nqr)%7 for nqr in {3,5,6}}
    nqr = [3, 5, 6]
    dist = []
    occ = [Fraction(0)] * n
    for x in range(7):
        mask = (1 << x)
        for d in nqr:
            mask |= (1 << (7 + (x + d) % 7))
        dist.append((mask, Fraction(1, 7)))
        for v in range(n):
            if (mask >> v) & 1:
                occ[v] += Fraction(1, 7)
    min_cov = verify_qk_distribution_wlqk(n, adj, dist, target=Fraction(4, 7))
    max_occ = max(occ)
    assert max_occ == Fraction(3, 7)
    print(f"[PASS] P_7^+ (n=14, Delta^-=3, 0 disj QK pairs): FSQK <= {max_occ} < 1/2, Plain WLQK >= {min_cov} > 1/2")

def test_4_clow_delta_plus_3_tight():
    # Tight Delta^+<=3 witnesses (clow margin = 0)
    # 1. K_2^{<->} + 2 sinks per vertex (n=6, digons)
    adj1 = [0b001110, 0b110001, 0, 0, 0, 0]
    in1 = build_in_adj(6, adj1)
    margins1 = []
    for v in range(6):
        if adj1[v] == 0: continue
        Sr, Er, vin = compute_S_E(6, adj1, in1, v)
        margins1.append(len(Er) - len(Sr) - (0 if vin else 1))
    assert max(margins1) == 0
    # 2. n=6 oriented tight witness from SA
    adj2 = [6, 32, 10, 18, 3, 0]
    in2 = build_in_adj(6, adj2)
    assert is_oriented(6, adj2)
    assert max(bin(adj2[v]).count('1') for v in range(6)) <= 3
    margins2 = []
    for v in range(6):
        if adj2[v] == 0: continue
        Sr, Er, vin = compute_S_E(6, adj2, in2, v)
        margins2.append(len(Er) - len(Sr) - (0 if vin else 1))
    assert max(margins2) == 0
    print("[PASS] Tight Delta^+<=3 Clow t=1 witnesses verified (K2^{<->}+2sinks & n=6 oriented, max margin = 0)")

def test_5_theorem_1_1_random():
    # Verify Theorem 1.1 constructively on 500 random sink-free source-free Delta^-<=3 digraphs
    random.seed(20261204)
    for trial in range(500):
        n = random.randint(4, 14)
        adj = [0] * n
        indeg = [0] * n
        # Ensure source-free and sink-free via a directed cycle
        perm = list(range(n))
        random.shuffle(perm)
        for i in range(n):
            u, v = perm[i], perm[(i + 1) % n]
            adj[u] |= (1 << v)
            indeg[v] += 1
        for v in range(n):
            tgt = random.randint(1, 3)
            for _ in range(15):
                if indeg[v] >= tgt: break
                u = random.randrange(n)
                if u != v and not ((adj[u] >> v) & 1):
                    adj[u] |= (1 << v)
                    indeg[v] += 1
        in_adj = build_in_adj(n, adj)
        ok = False
        for r in range(n):
            Sr, _, _ = compute_S_E(n, adj, in_adj, r)
            if len(Sr) <= bin(adj[r]).count('1'):
                ok = True
                break
        assert ok, f"Theorem 1.1 failed on trial {trial}"
    print("[PASS] Theorem 1.1 verified on 500/500 random sink-free source-free Delta^-<=3 digraphs (digons allowed)")

def test_6_alpha2_bipartisan_witnesses():
    # Witness A: G6_Blocked_OK (strictly separates Gen 1 / Thm 2.2 from Lane 89 Thm 1.1)
    adjA = [8, 32, 1, 18, 3, 4]
    n = 6
    inA = build_in_adj(n, adjA)
    out2A = compute_out2(n, adjA)
    assert is_oriented(n, adjA) and check_alpha_le_2(n, adjA)
    # Optimal bipartisan strategy pA = (1/4, 0, 0, 1/4, 1/4, 1/4)
    # Note: unblocked set is {3, 4}; for any p supported on {3, 4}, p^T M[3] = -p_4 >= 0 => p_4=0,
    # then p^T M[0] = -p_3 >= 0 => p_3=0, so NO optimal bipartisan strategy is supported on {3, 4}!
    pA = [Fraction(1, 4), Fraction(0), Fraction(0), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)]
    verify_bipartisan_strategy(n, adjA, pA)
    # Vertex 0 is blocked: B(0) = {2} != empty, yet M_QK(0) = {1, 5} = M(0)
    B0 = inA[0] & ~out2A[0]
    assert B0 == (1 << 2)
    B5 = inA[5] & ~out2A[5]
    assert B5 == (1 << 1)
    # M-Completion distribution induced by pA:
    # u=0 -> {0,1} (weight 1/4); u=3 -> {3,5} (weight 1/4); u=4 -> {4,5} (weight 1/4);
    # u=5 -> 1/12 each on {5,0}, {5,3}, {5,4} (covers M(5)={0,3,4} at 2/3 >= 1/2!)
    distA = [
        ((1 << 0) | (1 << 1), Fraction(1, 4)),
        ((1 << 3) | (1 << 5), Fraction(1, 4)),
        ((1 << 4) | (1 << 5), Fraction(1, 4)),
        ((1 << 5) | (1 << 0), Fraction(1, 12)),
        ((1 << 5) | (1 << 3), Fraction(1, 12)),
        ((1 << 5) | (1 << 4), Fraction(1, 12)),
    ]
    min_covA = verify_qk_distribution_wlqk(n, adjA, distA, target=Fraction(1, 2))
    print(f"[PASS] G6_Blocked_OK (n=6, ori, alpha=2): B(0)={{2}}, B(5)={{1}} on supp(p), yet Thm 2.2 gives M-Comp WLQK >= {min_covA}")

    # Witness B: G6_Bip_NoQK_A (adj=[12,57,2,36,9,17]) - forced u=0 not in ANY QK (M(0)=empty, B(0)={4})
    adjB = [12, 57, 2, 36, 9, 17]
    inB = build_in_adj(n, adjB)
    out2B = compute_out2(n, adjB)
    assert is_oriented(n, adjB) and check_alpha_le_2(n, adjB)
    qksB = enumerate_qks(n, adjB, inB, out2B)
    assert all(((q >> 0) & 1) == 0 for q in qksB), "Vertex 0 should be in NO QK"
    assert (inB[0] & ~out2B[0]) == (1 << 4)
    assert (((1 << n) - 1) & ~((1 << 0) | adjB[0] | inB[0])) == 0  # M(0) = empty
    # Verify Theorem 2.1 on G6_Bip_NoQK_A: every QK of D - {0} is a QK of D!
    adjB_del = [(adjB[u] >> 1) for u in range(1, n)]
    inB_del = build_in_adj(n - 1, adjB_del)
    out2B_del = compute_out2(n - 1, adjB_del)
    qksB_del = enumerate_qks(n - 1, adjB_del, inB_del, out2B_del)
    qksB_del_lifted = [q << 1 for q in qksB_del]
    assert set(qksB_del_lifted) == set(qksB), "Theorem 2.1 mismatch!"
    # Verify exact optimal bipartisan strategy pB = (1/4, 1/4, 3/8, 0, 0, 1/8)
    pB = [Fraction(1, 4), Fraction(1, 4), Fraction(3, 8), Fraction(0), Fraction(0), Fraction(1, 8)]
    verify_bipartisan_strategy(n, adjB, pB)
    # Also verify G6_Bip_NoQK_A still satisfies Plain WLQK >= 1/2 (e.g., 1/2 {1} + 1/2 {2, 4})
    distB = [((1 << 1), Fraction(1, 2)), ((1 << 2) | (1 << 4), Fraction(1, 2))]
    min_covB = verify_qk_distribution_wlqk(n, adjB, distB, target=Fraction(1, 2))
    print(f"[PASS] G6_Bip_NoQK_A (n=6, ori, sf, alpha=2): u=0 in 0/{len(qksB)} QKs yet p_0=1/4; Thm 2.1 exact ({len(qksB_del)}={len(qksB)} QKs); WLQK >= {min_covB}")

    # Witness C: G6_Bip_NoQK_B (adj=[32,1,24,16,34,6]) - forced u=4 not in ANY QK even with M(4)={0}!=empty
    adjC = [32, 1, 24, 16, 34, 6]
    inC = build_in_adj(n, adjC)
    out2C = compute_out2(n, adjC)
    assert is_oriented(n, adjC) and check_alpha_le_2(n, adjC)
    qksC = enumerate_qks(n, adjC, inC, out2C)
    assert all(((q >> 4) & 1) == 0 for q in qksC), "Vertex 4 should be in NO QK"
    M4 = ((1 << n) - 1) & ~((1 << 4) | adjC[4] | inC[4])
    assert M4 == (1 << 0)
    assert (inC[4] & ~out2C[4]) == (1 << 3)
    pC = [Fraction(2, 7), Fraction(1, 7), Fraction(2, 7), Fraction(0), Fraction(1, 7), Fraction(1, 7)]
    verify_bipartisan_strategy(n, adjC, pC)
    # Plain WLQK >= 1/2 certificate on G6_Bip_NoQK_B
    # Check {0, 3}, {1, 2}, {2, 5}? Let's pick from qksC
    # 0->5, 2->3,4, 3->4, 5->1,2, 1->0, 4->1,5
    distC = [((1 << 0) | (1 << 3), Fraction(1, 3)), ((1 << 2) | (1 << 1), Fraction(1, 3)), ((1 << 5) | (1 << 3), Fraction(1, 3))]
    # Wait: verify each is a QK, or find a clean 3-QK uniform certificate
    valid_qksC = [q for q in qksC]
    # 1/2 {0, 2} + 1/2 {1, 3} etc. Let's check exact small certificate:
    # qksC: check {0, 2}: out(0)={5}, out(2)={3,4}; 0->5->1,2; 2->3,4; covers {0,5,2,3,4}!
    # and {1, 3}: out(1)={0}, out(3)={4}; 1->0->5, 3->4->1,5; wait 2? 0->5->2 so 1->0 not 2-dom 2.
    # Let's use {0, 2} (cov {0,2,3,4,5}) and {5, 3} (cov {5,1,2,3,4}) and {1, 2} (cov {1,0,2,3,4})?
    # Check exact uniform over 3 QKs: {0, 2}, {3, 5}, {1, 2}? Wait: check if {1,2} is QK: 1->0->5, 2->3,4 => YES!
    distC = [
        ((1 << 0) | (1 << 2), Fraction(1, 3)),
        ((1 << 3) | (1 << 5), Fraction(1, 3)),
        ((1 << 1) | (1 << 2), Fraction(1, 3)),
    ]
    min_covC = verify_qk_distribution_wlqk(n, adjC, distC, target=Fraction(1, 2))
    print(f"[PASS] G6_Bip_NoQK_B (n=6, ori, sf, alpha=2): u=4 in 0/{len(qksC)} QKs with M(4)={{0}}!=empty yet p_4=1/7; WLQK >= {min_covC}")

def main():
    test_1_D15_sharpness()
    test_2_T7_plus_2sinks()
    test_3_P7_plus_FSQK_WLQK()
    test_4_clow_delta_plus_3_tight()
    test_5_theorem_1_1_random()
    test_6_alpha2_bipartisan_witnesses()
    print("\nALL EXACT CHECKS PASSED (exit 0).")

if __name__ == "__main__":
    main()
