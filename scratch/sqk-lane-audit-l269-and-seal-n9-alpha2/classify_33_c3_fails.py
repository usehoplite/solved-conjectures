from fractions import Fraction
import itertools
from explore import all_qks
from probe_all import exact_lp_with_constraint

def classify():
    # Constraint from Master C3-Obstruction: w(u*) + w(M^-) <= 1/2
    c_uM = [1, 0, 0, 0, 0, 1, 1, 1]
    aM_reps = [0b000, 0b001, 0b011, 0b111]
    fails = []
    total = 0
    fails_by_aM = {k: 0 for k in aM_reps}
    min_t = Fraction(1)
    # Also track how many have NO independent pair between B and M^- (i.e. all 0s absent), or how many have B->M^- = 0
    has_nonedge_BM = 0
    has_B_to_M = 0

    for aM in aM_reps:
        for bm_code in itertools.product((0, 1, 2), repeat=9):
            r1 = bm_code[3:6] + bm_code[6:9] + bm_code[0:3]
            r2 = bm_code[6:9] + bm_code[0:3] + bm_code[3:6]
            if bm_code > r1 or bm_code > r2:
                continue
            if aM in (0b000, 0b111):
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
            t, _, info = exact_lp_with_constraint(n, qks_0, [(c_uM, Fraction(1, 2))])
            if t < Fraction(1, 2):
                fails.append((aM, bm_code, t, info[0] if info else None))
                fails_by_aM[aM] += 1
                if t < min_t and t > 0:
                    min_t = t
                if 0 in bm_code:
                    has_nonedge_BM += 1
                if 1 in bm_code:
                    has_B_to_M += 1

    print(f"Total: {total}, Fails under w(u*)+w(M^-)<=1/2: {len(fails)}")
    print("Fails by aM:", {f"{k:03b}": v for k, v in fails_by_aM.items()})
    print(f"Among fails: has non-edge B-M: {has_nonedge_BM}, has B->M arc: {has_B_to_M}, min positive t: {min_t}")
    # Group by t value
    from collections import Counter
    tc = Counter(f[2] for f in fails)
    print("t distribution:", {str(k): v for k, v in sorted(tc.items())})
    # Print some examples for each aM != 000
    for aM in (0b001, 0b011, 0b111):
        ex = [f for f in fails if f[0] == aM]
        print(f"--- aM={aM:03b} ({len(ex)} fails) ---")
        for f in ex[:5]:
            print(f"  bm={f[1]}, t={f[2]}, w={[str(x) for x in f[3]] if f[3] else None}")

if __name__ == "__main__":
    classify()
