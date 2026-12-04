import random
from fractions import Fraction

def nplus_closed(out, mask):
    res = mask
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        res |= out[u]
        m ^= lb
    return res

def npp_closed(out, mask):
    return nplus_closed(out, nplus_closed(out, mask))

def is_qk(n, out, mask):
    m = mask
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        if out[u] & mask:
            return False
        m ^= lb
    return npp_closed(out, mask) == (1 << n) - 1

def find_bipartite_1kernel(n, out, sub_mask, A_mask, B_mask):
    # Richardson's / bipartite 1-kernel algorithm on D[sub_mask] (guaranteed to exist since bipartite is KP)
    # Recursively peel sources of D[rem], put them in K, delete their closed out-neighborhood.
    # When source-free, ANY remaining color class (say A & rem) is a 1-kernel of D[rem]!
    K = 0
    rem = sub_mask
    while rem:
        # Find sources of D[rem]
        srcs = 0
        m = rem
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            # Check if any v in rem has v -> u
            has_in = False
            r = rem
            while r:
                lb2 = r & -r
                v = lb2.bit_length() - 1
                if out[v] & lb:
                    has_in = True
                    break
                r ^= lb2
            if not has_in:
                srcs |= lb
            m ^= lb
        if srcs == 0:
            # Source-free bipartite: A & rem is a 1-kernel of D[rem]!
            K |= (A_mask & rem)
            break
        K |= srcs
        rem &= ~nplus_closed(out, srcs)
    # Verify K is a 1-kernel of D[sub_mask]
    assert (K & sub_mask) == K
    assert (nplus_closed(out, K) & sub_mask) == sub_mask
    m = K
    while m:
        lb = m & -m
        u = lb.bit_length() - 1
        assert (out[u] & K) == 0
        m ^= lb
    return K

def find_1kernel_containing(n, out, S_mask, A_mask, B_mask, x):
    # Check if there exists a 1-kernel of D[S] containing x:
    # x is in some 1-kernel iff x has no in-neighbor in K_forced, equivalently:
    # pick x, delete N^+[x] and N^-(x) (no! in a 1-kernel containing x, no y in N^-(x) can be in K,
    # AND every y in N^-(x)\N^+(x) must be 1-dominated by K\{x} in S \ (N^+[x] U N^-(x))?
    # Wait: simpler! Just check in D[S] directly by peeling forced sources; if x is in N^+(srcs), impossible;
    # otherwise we can test both A_rem and B_rem at the source-free core!
    # Wait: in a bipartite digraph, is every vertex in the source-free core in either A_rem or B_rem?
    # YES!! Because in a source-free bipartite digraph D[rem], BOTH (A & rem) AND (B & rem) are 1-kernels of D[rem]!!
    # WAIT A SECOND! That's ANOTHER awesome fact:
    # Let's peel sources of D[S] iteratively: K_forced = sources peeled, banned = N^+(K_forced).
    # In the remaining source-free core rem: BOTH (K_forced | (A & rem)) and (K_forced | (B & rem)) are 1-kernels of D[S]!!
    K_forced = 0
    rem = S_mask
    while rem:
        srcs = 0
        m = rem
        while m:
            lb = m & -m
            u = lb.bit_length() - 1
            has_in = False
            r = rem
            while r:
                lb2 = r & -r
                v = lb2.bit_length() - 1
                if out[v] & lb:
                    has_in = True
                    break
                r ^= lb2
            if not has_in:
                srcs |= lb
            m ^= lb
        if srcs == 0:
            break
        K_forced |= srcs
        rem &= ~nplus_closed(out, srcs)
    K_A = K_forced | (A_mask & rem)
    K_B = K_forced | (B_mask & rem)
    if K_A & (1 << x):
        return K_A
    if K_B & (1 << x):
        return K_B
    return None

def build_handshaking_assignment(n, out, in_adj, A_mask, B_mask, T_mask):
    # Assumes D is source-free and in-domination-free!
    all_mask = (1 << n) - 1
    S_mask = A_mask | B_mask

    # Step 1: Q_t for each t in T
    Q_T = {}
    for t in range(n):
        if T_mask & (1 << t):
            mt = all_mask & ~(out[t] | in_adj[t] | (1 << t))
            assert (mt & T_mask) == 0
            at = find_bipartite_1kernel(n, out, mt, A_mask, B_mask)
            qt = (1 << t) | at
            assert is_qk(n, out, qt), f"Q_t failed for t={t}"
            Q_T[t] = qt

    def lift_S_ind(I):
        # If I is QK of D, return I; else if v in T \ N^{++}[I], return Q_T[v]
        npp = npp_closed(out, I)
        missed_T = T_mask & ~npp
        if missed_T:
            v = (missed_T & -missed_T).bit_length() - 1
            # Verify Domination Lemma!
            covI = nplus_closed(out, I)
            covQv = nplus_closed(out, Q_T[v])
            assert (covQv & covI) == covI, "Domination Lemma failed!"
            return Q_T[v]
        assert npp == all_mask
        assert is_qk(n, out, I)
        return I

    K0 = find_bipartite_1kernel(n, out, S_mask, A_mask, B_mask)
    Q_K0 = lift_S_ind(K0)

    # Iterative absorption for a color class C (B or A) against opp_src (A_src or B_src)
    def absorb_class(C_mask, opp_mask):
        # opp_src = {u in opp_mask : in_adj[u] & C_mask == 0}
        opp_src = 0
        for u in range(n):
            if (opp_mask & (1 << u)) and (in_adj[u] & C_mask) == 0:
                opp_src |= (1 << u)
        U = 0
        while True:
            nplus_U = nplus_closed(out, U) & C_mask
            Qk = (C_mask & ~nplus_U) | U
            npp = npp_closed(out, Qk)
            missed_T = T_mask & ~npp
            if missed_T:
                v = (missed_T & -missed_T).bit_length() - 1
                return U, Q_T[v]
            W = opp_src & ~npp
            if W == 0:
                assert is_qk(n, out, Qk)
                return U, Qk
            U |= W

    U_B, Q_B_fin = absorb_class(B_mask, A_mask)
    U_A, Q_A_fin = absorb_class(A_mask, B_mask)

    nplus_UB = nplus_closed(out, U_B) & B_mask
    nplus_UA = nplus_closed(out, U_A) & A_mask

    assign = {}
    for x in range(n):
        if T_mask & (1 << x):
            assign[x] = Q_T[x]
        else:
            Kx = find_1kernel_containing(n, out, S_mask, A_mask, B_mask, x)
            if Kx is not None:
                assign[x] = lift_S_ind(Kx)
            elif B_mask & (1 << x):
                assign[x] = Q_K0 if (nplus_UB & (1 << x)) else Q_B_fin
            else:
                assign[x] = Q_K0 if (nplus_UA & (1 << x)) else Q_A_fin

    # Verify exact Handshaking matrix!
    covs = {x: nplus_closed(out, assign[x]) for x in range(n)}
    for x in range(n):
        assert covs[x] & (1 << x), f"Diagonal failed for {x}"
        for y in range(x + 1, n):
            assert (covs[x] & (1 << y)) or (covs[y] & (1 << x)), f"Handshaking failed for pair ({x}, {y})"
    return assign

def main():
    rng = random.Random(2026)
    tested = 0
    case2_cnt = 0
    both_src_cnt = 0
    for trial in range(50000):
        if tested >= 500:
            break
        nA = rng.randint(2, 4)
        nB = rng.randint(2, 4)
        nT = rng.randint(2, 4)
        n = nA + nB + nT
        A_mask = (1 << nA) - 1
        B_mask = ((1 << nB) - 1) << nA
        T_mask = ((1 << nT) - 1) << (nA + nB)
        out = [0] * n
        in_adj = [0] * n
        def add(u, v):
            out[u] |= (1 << v)
            in_adj[v] |= (1 << u)
        # Force sources in A (vertex 0) and sometimes also in B (vertex nA)
        force_b_src = (trial % 2 == 0)
        for a in range(nA):
            for b in range(nA, nA + nB):
                if a == 0:
                    if rng.random() < 0.5: add(a, b)
                elif force_b_src and b == nA:
                    if rng.random() < 0.5: add(b, a)
                else:
                    r = rng.randint(0, 3)
                    if r == 0: add(a, b)
                    elif r == 1: add(b, a)
                    elif r == 2 and rng.random() < 0.2: add(a, b); add(b, a)
        for i in range(nA + nB, n):
            for j in range(i + 1, n):
                r = rng.randint(0, 4)
                if r < 2: add(i, j)
                elif r < 4: add(j, i)
                else: add(i, j); add(j, i)
        for s in range(nA + nB):
            for t in range(nA + nB, n):
                r = rng.randint(0, 3)
                if r == 0: add(s, t)
                elif r == 1: add(t, s)
                elif r == 2 and rng.random() < 0.15: add(s, t); add(t, s)
        # Require source-free and in-domination-free
        if any(in_adj[v] == 0 for v in range(n)):
            continue
        indom = False
        for w in range(n):
            for v in range(n):
                if (out[w] & (1 << v)) and (in_adj[w] & ~in_adj[v]) == 0:
                    indom = True
                    break
            if indom: break
        if indom:
            continue
        tested += 1
        nppB = npp_closed(out, B_mask)
        if (nppB & T_mask) == T_mask and nppB != (1 << n) - 1:
            case2_cnt += 1
        if force_b_src:
            both_src_cnt += 1
        build_handshaking_assignment(n, out, in_adj, A_mask, B_mask, T_mask)
    print(f"[PASS] Verified constructive General Bipartite KP-Break Handshaking Proof on {tested} source-free in-domination-free instances (case2={case2_cnt}, both-side-src={both_src_cnt}), 0 failures!")

if __name__ == "__main__":
    main()
