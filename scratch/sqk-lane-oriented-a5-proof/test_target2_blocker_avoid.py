import random
from fractions import Fraction

# Target 2: For general digraphs (incl. digons), how often does EVERY Lemma-1 IS S subseteq U
# fail to have a B(S)-avoiding QK Q' in Q(H_2), where H_2 = D - N++_D[S] and B(S) = N^-_D(S) \ N++_D[S]?
# Also check: when does EVERY Lemma-1 IS S fail to have an IS T subseteq V(H_2)\B(S) with B(S) subseteq N^+_D(T)?

def is_source_free(n, adj):
    for v in range(n):
        if not any((adj[u] >> v) & 1 for u in range(n)):
            return False
    return True

def all_qks(n, adj, mask):
    # Enumerate all QKs of D[mask]
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    qks = []
    # Backtrack independent sets
    def bt(idx, cur_mask, forbidden):
        if idx == k:
            # check 2-domination inside mask
            out1 = 0
            tmp = cur_mask
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out1 |= (adj[v] & mask)
                tmp ^= lsb
            out2 = cur_mask | out1
            tmp = out1
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                out2 |= (adj[v] & mask)
                tmp ^= lsb
            if (out2 & mask) == mask:
                qks.append(cur_mask)
            return
        v = verts[idx]
        bt(idx + 1, cur_mask, forbidden)
        if not ((forbidden >> v) & 1):
            # v cannot have arc to cur_mask or from cur_mask
            if (adj[v] & cur_mask) == 0:
                bt(idx + 1, cur_mask | (1 << v), forbidden | (adj[v] & mask))
    bt(0, 0, 0)
    return qks

def all_indep_sets(n, adj, mask):
    verts = [v for v in range(n) if (mask >> v) & 1]
    k = len(verts)
    res = []
    def bt(idx, cur, forb):
        if idx == k:
            if cur: res.append(cur)
            return
        v = verts[idx]
        bt(idx + 1, cur, forb)
        if not ((forb >> v) & 1) and (adj[v] & cur) == 0:
            bt(idx + 1, cur | (1 << v), forb | (adj[v] & mask))
    bt(0, 0, 0)
    return res

def check_instance(n, adj, Q_mask, w_dict):
    # U = V \ Q (or in-cover of Q). Check with U = N^-(Q) \ Q (since Q is IS, N^-(Q) subseteq V\Q)
    # Wait: in Lane 58, U can be any in-cover of Q, and pushback w' on U pushes w(q) to in-neighbors of q in U.
    # For simplicity, first test with uniform pushback (splitting w(q) equally among N^-(q) cap U) AND with U = V\Q.
    U_mask = ((1 << n) - 1) ^ Q_mask
    # Pushback w' on U: split w(q) equally among N^-(q) cap U
    wp = [Fraction(0)] * n
    for q in range(n):
        if (Q_mask >> q) & 1:
            ins = [u for u in range(n) if ((U_mask >> u) & 1) and ((adj[u] >> q) & 1)]
            if not ins:
                return None # not source-free or Q not covered
            for u in ins:
                wp[u] += w_dict[q] / len(ins)
    total_w = sum(w_dict.values())
    # Find all Lemma-1 IS S subseteq U: w'(N^+_U[S]) > total_w / 2
    indep_U = all_indep_sets(n, adj, U_mask)
    lemma1_S = []
    for S in indep_U:
        n1 = S
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            n1 |= (adj[u] & U_mask)
            tmp ^= lsb
        wt = sum(wp[u] for u in range(n) if (n1 >> u) & 1)
        if wt * 2 > total_w:
            lemma1_S.append(S)
    assert len(lemma1_S) > 0 # Lemma 1 guarantees at least one!

    any_avoiding_qk = False
    any_thm12a = False
    for S in lemma1_S:
        # Compute N++_D[S]
        n1 = 0
        tmp = S
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            n1 |= adj[u]
            tmp ^= lsb
        n2 = S | n1
        tmp = n1
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            n2 |= adj[u]
            tmp ^= lsb
        H2_mask = ((1 << n) - 1) ^ n2
        # B(S) = N^-_D(S) \ N++_D[S]
        B_mask = 0
        for v in range(n):
            if ((H2_mask >> v) & 1) and (adj[v] & S):
                B_mask |= (1 << v)
        if B_mask == 0:
            any_avoiding_qk = True
            any_thm12a = True
            break
        # Check if any Q' in Q(H2) avoids B(S)
        qks = all_qks(n, adj, H2_mask)
        if any((qp & B_mask) == 0 for qp in qks):
            any_avoiding_qk = True
        # Check Thm 1.2A: exists IS T subseteq H2 \ B(S) with B(S) subseteq N^+_D(T)
        avail = H2_mask ^ B_mask
        for T in all_indep_sets(n, adj, avail):
            outT = 0
            tmp = T
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                outT |= adj[v]
                tmp ^= lsb
            if (B_mask & outT) == B_mask:
                any_thm12a = True
                break
    return any_avoiding_qk, any_thm12a, len(lemma1_S)

# Test on random source-free digraphs (both oriented and general incl. digons) for n=5..9!
rng = random.Random(2026)
for allow_digons in [False, True]:
    print(f"\n=== Target 2 scan: allow_digons={allow_digons} ===")
    for n in range(5, 10):
        tested = 0
        fail_avoid = 0
        fail_12a = 0
        first_fail_avoid = None
        first_fail_12a = None
        for _ in range(800):
            adj = [0] * n
            p = rng.uniform(0.25, 0.55)
            for i in range(n):
                for j in range(i + 1, n):
                    if allow_digons:
                        if rng.random() < p: adj[i] |= (1 << j)
                        if rng.random() < p: adj[j] |= (1 << i)
                    else:
                        r = rng.random()
                        if r < p: adj[i] |= (1 << j)
                        elif r < 2 * p: adj[j] |= (1 << i)
            if not is_source_free(n, adj):
                continue
            # Pick a random maximal IS Q of size >= 2
            q_list = []
            order = list(range(n))
            rng.shuffle(order)
            Q_mask = 0
            for v in order:
                if (adj[v] & Q_mask) == 0 and not any((adj[u] >> v) & 1 for u in q_list):
                    q_list.append(v)
                    Q_mask |= (1 << v)
            if len(q_list) < 2 or len(q_list) == n:
                continue
            w_dict = {q: Fraction(1, len(q_list)) for q in q_list}
            res = check_instance(n, adj, Q_mask, w_dict)
            if res is None:
                continue
            tested += 1
            av, t12a, nS = res
            if not av:
                fail_avoid += 1
                if first_fail_avoid is None:
                    first_fail_avoid = (adj, Q_mask, nS)
            if not t12a:
                fail_12a += 1
                if first_fail_12a is None:
                    first_fail_12a = (adj, Q_mask, nS)
        print(f"  n={n}: tested={tested}, fail_B_avoid_QK={fail_avoid}, fail_Thm12A={fail_12a}")
        if first_fail_avoid:
            adj, Q_mask, nS = first_fail_avoid
            print(f"    First fail_B_avoid_QK: Q={[i for i in range(n) if (Q_mask>>i)&1]}, adj={adj}")
