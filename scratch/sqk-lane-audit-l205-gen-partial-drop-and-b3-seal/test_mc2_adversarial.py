import random
from fractions import Fraction
from probe_t3 import all_pairs_dist2, kings, is_alpha2, is_sf
from probe_mc1_mc2 import all_qks, exact_lp_max_min_cov

def check_weights(n, adj, p, m):
    # Check if exists QK Q with p(N^+[Q]) - m(Q) >= 1/2 p(V) - 1/2 m(V)
    qks = all_qks(n, adj)
    rhs = Fraction(sum(p) - sum(m), 2)
    best = None
    best_q = None
    for q in qks:
        cov = q
        tmp = q
        while tmp:
            u = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            cov |= adj[u]
        val = sum(p[v] for v in range(n) if (cov >> v) & 1) - sum(m[v] for v in range(n) if (q >> v) & 1)
        if best is None or val > best:
            best = val
            best_q = q
    return best >= rhs, best - rhs, best_q

def main():
    # Re-generate the first 3 real MC2 digraphs and test adversarial weights
    # where p(4) is large, p(6) > p(5) > 0, p(0) is tuned, m(3) = 0 or 1/2
    adjs = [
        [32, 36, 96, 167, 14, 192, 139, 95],
        [32, 132, 96, 167, 14, 198, 139, 53],
        [160, 36, 32, 231, 14, 192, 137, 118],
    ]
    for idx, adj in enumerate(adjs):
        n = 8
        K, d2 = kings(n, adj)
        full = (1 << n) - 1
        U0, U1, U2 = full ^ d2[0], full ^ d2[1], full ^ d2[2]
        print(f"=== MC2 Witness #{idx} ===")
        print(f"  K={K}, U0={bin(U0)}, U1={bin(U1)}, U2={bin(U2)}")
        # Check 4 in A1 \ N^-(0), 5 in N0+(4), 6 in N0-(4)
        # Check if 6 is in A1 or N^+(z1)
        z1 = 3
        print(f"  3->6? {(adj[3]>>6)&1}, 6->3? {(adj[6]>>3)&1}, 5->6? {(adj[5]>>6)&1}, 6->5? {(adj[6]>>5)&1}")
        # Test adversarial weights: p(0)=10, p(4)=100, p(5)=30, p(6)=50, others 1; m(3)=100, m(7)=100
        p = [10, 1, 1, 0, 100, 30, 50, 0]
        m = [0, 0, 0, 100, 0, 0, 0, 100]
        ok, margin, best_q = check_weights(n, adj, p, m)
        print(f"  Adversarial weights: ok={ok}, margin={margin}, best_q={bin(best_q)}")
        # Check exact JSS t* using only QKs!
        qks = all_qks(n, adj)
        # Check StrongSim on V\{3} using 3-avoiding QKs
        qks_no3 = [q for q in qks if not ((q >> 3) & 1)]
        t_no3 = exact_lp_max_min_cov(n, adj, qks_no3, [v for v in range(n) if v != 3])
        print(f"  3-avoiding StrongSim on V\\{{3}}: t* = {t_no3}")

if __name__ == "__main__":
    main()
