import random
from fractions import Fraction
from explore_l204 import (
    all_qks, count_sp_and_ks, is_oriented, is_sc,
    is_source_free, is_irredundant_kernel
)

# 1. Get exact D10_disj_ori (KS=0) and D17_disj_ori (SP=0) by removing 6->9 (idx 6->9 in d10_disj)
w12 = [160, 3776, 2944, 528, 1, 2178, 3109, 2632, 513, 0, 2177, 513]
w12_disj = list(w12)
w12_disj[6] &= ~(1 << 0)  # delete 6 -> 0
w12_disj[0] |= (1 << 6)   # add 0 -> 6
w12_disj[6] &= ~(1 << 10) # delete 6 -> 10 so [0,2,3] misses 10 (private to 1)!
keep = [v for v in range(12) if v not in (9, 11)]
idx = {v: i for i, v in enumerate(keep)}
d10_disj = [0] * 10
for u in keep:
    for v in keep:
        if (w12_disj[u] >> v) & 1:
            d10_disj[idx[u]] |= (1 << idx[v])

A10 = [[u for u in range(10) if (d10_disj[u] >> k) & 1] for k in range(4)]
qks10, sp10, ks10 = count_sp_and_ks(10, d10_disj, 0b1111)
print(f"D10_disj_ori (fixed): ori={is_oriented(10, d10_disj)}, SF={is_source_free(10, d10_disj)}, irredK={is_irredundant_kernel(10, d10_disj, 0b1111)}, SC={is_sc(10, d10_disj)}")
print(f"  A_i={A10}, pairwise_disjoint={len(set(sum(A10, []))) == sum(len(a) for a in A10)}")
print(f"  |QKs|={len(qks10)}, SP={sp10}, KS={ks10}")
print(f"  out10={d10_disj}")

d17_disj = d10_disj + [0] * 7
for v in range(10, 17):
    d17_disj[0] |= (1 << v)
for i in range(7):
    for d in (1, 2, 4):
        d17_disj[10 + i] |= (1 << (10 + (i + d) % 7))
qks17, sp17, ks17 = count_sp_and_ks(17, d17_disj, 0b1111)
print(f"D17_disj_ori (fixed): ori={is_oriented(17, d17_disj)}, SF={is_source_free(17, d17_disj)}, irredK={is_irredundant_kernel(17, d17_disj, 0b1111)}, |QKs|={len(qks17)}, SP={sp17}, KS={ks17}")

# 2. Target 3 hit-rate benchmark on random Delta^-<=3 and Delta^+<=3 SC oriented digraphs!
def gen_random_sc_bounded(n, bound, mode, rng):
    # mode = 'in' (Delta^- <= bound) or 'out' (Delta^+ <= bound), oriented
    for _ in range(500):
        out = [0] * n
        # Start with a Hamiltonian cycle so it's SC
        for i in range(n):
            out[i] |= (1 << ((i + 1) % n))
        in_deg = [1] * n
        out_deg = [1] * n
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)
                 if not ((out[u] >> v) & 1) and not ((out[v] >> u) & 1)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if rng.random() < 0.45:
                if rng.random() < 0.5:
                    u, v = v, u
                if (mode == 'in' and in_deg[v] < bound) or (mode == 'out' and out_deg[u] < bound):
                    out[u] |= (1 << v)
                    out_deg[u] += 1
                    in_deg[v] += 1
        return out

def check_lifts(n, out):
    in_adj = [0] * n
    for u in range(n):
        m = out[u]
        while m:
            b = m & -m
            v = b.bit_length() - 1
            in_adj[v] |= (1 << u)
            m ^= b
    has_digon = False
    has_1tri = False
    has_gen_blocker = False
    has_serial_pair = False
    for k in range(n):
        Ak = in_adj[k]
        Bk = out[k] & ~Ak
        # Check if D - k is source-free
        dk_sf = True
        for v in range(n):
            if v == k: continue
            if (in_adj[v] & ~(1 << k)) == 0:
                dk_sf = False
                break
        if dk_sf:
            if Bk == 0:
                has_digon = True
            # Check B_k <= N^-_{D-k}(A_k)
            tri_ok = True
            m = Bk
            while m:
                b_bit = m & -m
                b = b_bit.bit_length() - 1
                if (out[b] & Ak) == 0:
                    tri_ok = False
                    break
                m ^= b_bit
            if tri_ok:
                if Bk.bit_count() <= 1:
                    has_1tri = True
                    has_gen_blocker = True
                else:
                    # Check Condition (b): exists c in V\{k} s.t. U = (N^-_{D-k}[c] \ A_k) is disjoint from B_k
                    # and every u in U is adjacent to every b in B_k
                    for c in range(n):
                        if c == k: continue
                        U = ((in_adj[c] & ~(1 << k)) | (1 << c)) & ~Ak
                        if U & Bk:
                            continue
                        ok_c = True
                        um = U
                        while um:
                            ub = um & -um
                            u = ub.bit_length() - 1
                            adj_u = out[u] | in_adj[u]
                            if (Bk & adj_u) != Bk:
                                ok_c = False
                                break
                            um ^= ub
                        if ok_c:
                            has_gen_blocker = True
                            break
        # Check Serial-Pair JSS Lift: d^-(k)=1, d^+(k)=1, N^+(k)={b}, N^-(b)={k}, N^+(b) <= N^-(k), D-{k,b} SF
        if in_adj[k].bit_count() == 1 and out[k].bit_count() == 1:
            b = out[k].bit_length() - 1
            if in_adj[b] == (1 << k) and (out[b] & ~in_adj[k]) == 0:
                # Check D - {k, b} is SF
                kb = (1 << k) | (1 << b)
                sf2 = True
                for v in range(n):
                    if (kb >> v) & 1: continue
                    if (in_adj[v] & ~kb) == 0:
                        sf2 = False
                        break
                if sf2:
                    has_serial_pair = True
    return has_digon, has_1tri, has_gen_blocker, has_serial_pair

rng = random.Random(204)
for mode in ('in', 'out'):
    for n in (7, 9, 11):
        c_dig = c_1tri = c_gen = c_ser = c_any = 0
        trials = 500
        for _ in range(trials):
            g = gen_random_sc_bounded(n, 3, mode, rng)
            d, t1, gb, sp = check_lifts(n, g)
            c_dig += d
            c_1tri += t1
            c_gen += gb
            c_ser += sp
            c_any += (gb or sp)
        print(f"Oriented SC Delta^{'-' if mode=='in' else '+'}<=3 n={n:2d}: digon={c_dig}/{trials}, 1-tri={c_1tri}/{trials}, gen-blocker={c_gen}/{trials}, serial-pair={c_ser}/{trials}, union={c_any}/{trials}")
