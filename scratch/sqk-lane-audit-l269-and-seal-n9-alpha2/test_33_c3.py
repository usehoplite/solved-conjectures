from fractions import Fraction
import itertools
from explore import all_qks, exact_wlqk_lp
from probe_all import exact_lp_with_constraint

def test_33_c3_all():
    """
    Test all H_tilde(3,3) with B = C3, M^- = C3.
    Vertices: 0=u*, 1=a*, 2,3,4=B (2->3->4->2), 5,6,7=M^- (5->6->7->5).
    u* -> a*, M^- -> u*.
    Between B and M^-: 3^9 possibilities (0=none, 1=b->m, 2=m->b).
    From a* to M^-: 2^3 = 8 possibilities (canonicalized up to C3 symmetry of M^-: 4 reps: 000, 100, 110, 111).
    Also require delta^-(m) >= 2 in H_tilde? Wait: in D, m has in-neighbors in M^- (1), B, and A (represented by a*->m,
    though a*->m could represent >= 1 arcs from A to m!). So in H_tilde, d^-(m) >= 2 holds whenever m has >=1 in-neighbor
    in B u {a*}, i.e., if a* !-> m then m must have >=1 in-neighbor in B!
    Let's test with:
      (a) SC requirement: u* can reach M^-? In H_tilde, a* -> M^- must be non-empty OR B -> M^-? Wait: u* only has arc to a*,
          so if a* has NO out-arcs to M^- (and none to B), u* cannot reach M^-!
          Wait: in D, a in A could have arcs to B! So a* could have arcs to B!
          To be conservative (fewer QKs), we test WITHOUT a*->B arcs, and require at least one a*->m OR we test ALL 4 reps of a*->M^-.
    """
    c_M = [0, 0, 0, 0, 0, 1, 1, 1]
    c_BM = [0, 0, Fraction(1,2), Fraction(1,2), Fraction(1,2), 1, 1, 1]

    # Symmetry reduction on a* -> M^-: 4 canonical masks: 0b000, 0b001, 0b011, 0b111
    # Wait: if a* -> M^- is 0b000, then u* has NO path to M^- in H_tilde (without a*->B), so {u*, b} can only reach M^- via b->M^-!
    aM_reps = [0b000, 0b001, 0b011, 0b111]

    fails_BM = []
    fails_M = []
    total = 0
    # Quick check: also check if we can canonicalize B by C3 rotation (3x speedup)
    for aM in aM_reps:
        for bm_code in itertools.product((0, 1, 2), repeat=9):
            # Canonicalize under C3 rotation of B = (2,3,4)
            # bm_code[3*i + j] is relation between b_i and m_j
            r1 = bm_code[3:6] + bm_code[6:9] + bm_code[0:3]
            r2 = bm_code[6:9] + bm_code[0:3] + bm_code[3:6]
            if bm_code > r1 or bm_code > r2:
                continue
            # If aM is 0b000 or 0b111, can also canonicalize under C3 rotation of M^-
            if aM in (0b000, 0b111):
                m1 = tuple(bm_code[3*i + (j+1)%3] for i in range(3) for j in range(3))
                m2 = tuple(bm_code[3*i + (j+2)%3] for i in range(3) for j in range(3))
                # check all 9 rotations
                is_min = True
                for db in range(3):
                    for dm in range(3):
                        if db == 0 and dm == 0:
                            continue
                        rot = tuple(bm_code[3*((i+db)%3) + (j+dm)%3] for i in range(3) for j in range(3))
                        if rot < bm_code:
                            is_min = False
                            break
                    if not is_min:
                        break
                if not is_min:
                    continue

            # Check delta^-(m) >= 2 in D => each m must have at least one in-neighbor in B u {a*}
            ok_din = True
            for j in range(3):
                in_from_a = (aM >> j) & 1
                in_from_B = sum(1 for i in range(3) if bm_code[3*i + j] == 1)
                if in_from_a + in_from_B == 0:
                    ok_din = False
                    break
            if not ok_din:
                continue

            total += 1
            n = 8
            adj = [0]*n
            adj[0] |= (1 << 1)
            for j in range(3):
                adj[5+j] |= (1 << 0)
                if (aM >> j) & 1:
                    adj[1] |= (1 << (5+j))
            adj[2] |= (1 << 3); adj[3] |= (1 << 4); adj[4] |= (1 << 2)
            adj[5] |= (1 << 6); adj[6] |= (1 << 7); adj[7] |= (1 << 5)
            for i in range(3):
                for j in range(3):
                    c = bm_code[3*i + j]
                    if c == 1:
                        adj[2+i] |= (1 << (5+j))
                    elif c == 2:
                        adj[5+j] |= (1 << (2+i))

            qks = all_qks(n, adj)
            qks_0 = [(q, c) for (q, c) in qks if not ((q >> 1) & 1)]

            # Quick check: under w_u + w_a + 1/2 w_B >= 1/2 (i.e. 1/2 w_B + w_M <= 1/2)
            t_bm, _, info_bm = exact_lp_with_constraint(n, qks_0, [(c_BM, Fraction(1, 2))])
            if t_bm < Fraction(1, 2):
                fails_BM.append((aM, bm_code, t_bm, len(qks_0), info_bm[0] if info_bm else None))

    print(f"Total canonical (B=C3, M^-=C3, d^-(m)>=2) H_tilde(3,3) tested: {total}")
    print(f"Failures under w_u + w_a + w_B/2 >= 1/2: {len(fails_BM)}")
    for f in fails_BM[:10]:
        print(f"  aM={f[0]:03b}, bm={f[1]}, t={f[2]}, #Q0={f[3]}, w={[str(x) for x in f[4]] if f[4] else None}")

if __name__ == "__main__":
    test_33_c3_all()
