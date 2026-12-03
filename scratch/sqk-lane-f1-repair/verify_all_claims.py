"""Standalone exact verifier for all claims in scratch/sqk-lane-f1-repair/REPORT.md."""
from fractions import Fraction
import sys

sys.path.insert(0, "scratch/sqk-lane-f1-repair")
from test_hv_barrier import exact_game_val, all_qks, cov_of


def make_circulant(n, S):
    out_mask = [0] * n
    for u in range(n):
        m = 0
        for d in S:
            m |= 1 << ((u + d) % n)
        out_mask[u] = m
    return out_mask


def is_in_domination_free(n, out_mask):
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (out_mask[u] >> v) & 1:
                in_mask[v] |= 1 << u
    for w in range(n):
        for v in range(n):
            if w != v and ((out_mask[w] >> v) & 1):
                if (in_mask[w] & ~in_mask[v]) == 0:
                    return False
    return True


def verify_c11_hv_barrier():
    n = 11
    S = [1, 3, 4, 5]
    out_mask = make_circulant(n, S)
    full = (1 << n) - 1
    # Verify oriented, sink-free, source-free, in-domination-free
    oriented = all(not (((out_mask[u] >> v) & 1) and ((out_mask[v] >> u) & 1)) for u in range(n) for v in range(n))
    assert oriented, "Not oriented"
    assert is_in_domination_free(n, out_mask), "Has in-domination"
    assert all(out_mask[u] != 0 for u in range(n)), "Has sink"

    # Verify exact 2-point certificate at EVERY vertex v in 0..10
    for v in range(n):
        in_v = sum((1 << u) for u in range(n) if (out_mask[u] >> v) & 1)
        hv = full & ~((1 << v) | out_mask[v])
        verts_hv = [u for u in range(n) if (hv >> u) & 1]
        assert len(verts_hv) == 6

        q1 = 1 << ((v + 6) % n)
        q2 = 1 << ((v + 8) % n)
        qks_hv = set(all_qks(n, out_mask, hv))
        assert q1 in qks_hv and q2 in qks_hv, "Singletons not QKs of H_v"
        # Both meet N_D^-(v) (Case B)
        assert (q1 & in_v) != 0 and (q2 & in_v) != 0, "Not Case B"
        # Both cover only 5 < 11/2 vertices in D
        assert cov_of(out_mask, q1).bit_count() == 5
        assert cov_of(out_mask, q2).bit_count() == 5
        # Yet their H_v-closed-out-neighborhoods union to all of H_v!
        c1 = cov_of(out_mask, q1) & hv
        c2 = cov_of(out_mask, q2) & hv
        assert (c1 | c2) == hv, "Do not cover H_v"
        # Exact LP check on full B_v
        bad_covs = []
        for q in qks_hv:
            res = q if (q & in_v) else (q | (1 << v))
            if 2 * cov_of(out_mask, res).bit_count() < n:
                bad_covs.append(cov_of(out_mask, q) & hv)
        val_v, _ = exact_game_val(verts_hv, bad_covs)
        assert val_v == Fraction(1, 2), f"Unexpected val_v={val_v}"

    # Also verify M(0) on C_11([1,3,4,5]) has NO barrier (val = 0)
    in0 = sum((1 << u) for u in range(n) if (out_mask[u] & 1))
    m0 = full & ~(1 | out_mask[0] | in0)
    qks_m0 = all_qks(n, out_mask, m0)
    assert m0 == ((1 << 2) | (1 << 9)) and qks_m0 == [1 << 9]
    assert cov_of(out_mask, (1 << 0) | (1 << 9)).bit_count() == 8
    print("PASS 1: C_11({1,3,4,5}) H_v black-box barrier verified at all 11 vertices (val_Hv(B_v) = 1/2); M(0) has val = 0.")


def verify_c3_blocker_not_in_any_qk():
    # 7-vertex C3-blocker on vertex 0: 1,2,3 -> 0; 4->5->6->4; 4->1, 5->2, 6->3
    n = 7
    out_mask = [0] * n
    for u, v in [(1, 0), (2, 0), (3, 0), (4, 5), (5, 6), (6, 4), (4, 1), (5, 2), (6, 3)]:
        out_mask[u] |= 1 << v
    full = (1 << n) - 1
    qks = all_qks(n, out_mask, full)
    containing_0 = [q for q in qks if (q & 1)]
    assert len(containing_0) == 0, f"Expected 0 QKs containing 0, got {containing_0}"
    print(f"PASS 2: 7-vertex C3-blocker verified: 0/{len(qks)} QKs of D contain vertex 0.")


def verify_f1_circulants_small():
    # Quick exact check of all circulants n = 5..11 (2032 circulants)
    checked = 0
    for n in range(5, 12):
        full = (1 << n) - 1
        for mask in range(1, 1 << (n - 1)):
            S = [d + 1 for d in range(n - 1) if (mask >> d) & 1]
            out_mask = make_circulant(n, S)
            in0 = sum((1 << u) for u in range(n) if (out_mask[u] & 1))
            m0 = full & ~(1 | out_mask[0] | in0)
            r2 = [0] * n
            for u in range(n):
                m = out_mask[u]
                ru = (1 << u) | m
                while m:
                    lsb = m & -m
                    ru |= out_mask[lsb.bit_length() - 1]
                    m ^= lsb
                r2[u] = ru
            best_c = 0
            for q in all_qks(n, out_mask, m0):
                reach = r2[0]
                m = q
                while m:
                    lsb = m & -m
                    reach |= r2[lsb.bit_length() - 1]
                    m ^= lsb
                if reach == full:
                    c = cov_of(out_mask, q | 1).bit_count()
                    if c > best_c:
                        best_c = c
            assert 2 * best_c >= n, f"F1 failed on C_{n}({S}): {best_c}/{n}"
            checked += 1
    print(f"PASS 3: All {checked} circulants C_n(S) (n=5..11) satisfy F1(D) != empty and val(F1(D)) >= 1/2.")


if __name__ == "__main__":
    verify_c11_hv_barrier()
    verify_c3_blocker_not_in_any_qk()
    verify_f1_circulants_small()
    print("ALL CLAIMS VERIFIED.")
