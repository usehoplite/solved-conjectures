from fractions import Fraction
import itertools
import random
from explore import all_qks, exact_wlqk_lp
from probe_all import exact_lp_with_constraint

def is_okp(n, adj):
    """Check if every nonempty induced subdigraph has an out-kernel."""
    # DP over subsets: S has an OK iff there is an indep subset K <= S with N^+[K] cap S == S.
    # Actually for n <= 7, just check all nonempty subsets!
    # Precompute undirected adjacency
    undir = [0]*n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    # List all independent sets
    indep = [0]
    for u in range(n):
        indep.extend([s | (1 << u) for s in indep if (s & undir[u]) == 0])
    # Precompute N^+[K] for each indep K
    nplus = [adj[u] | (1 << u) for u in range(n)]
    cov_indep = []
    for K in indep:
        if K == 0: continue
        c = 0
        tmp = K
        while tmp:
            b = tmp & -tmp
            c |= nplus[b.bit_length() - 1]
            tmp ^= b
        cov_indep.append((K, c))
    for mask in range(1, 1 << n):
        found = False
        for K, c in cov_indep:
            if (K & mask) == K and (c & mask) == mask:
                found = True
                break
        if not found:
            return False
    return True

def is_two_okp(n, adj):
    """Check if V can be partitioned into V1 u V2 with both OKP."""
    full = (1 << n) - 1
    # Precompute OKP for all subsets!
    # S is OKP iff S is OK-having AND all S\{v} are OKP.
    undir = [0]*n
    for u in range(n):
        for v in range(n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                undir[u] |= (1 << v)
    nplus = [adj[u] | (1 << u) for u in range(n)]
    indep = [0]
    for u in range(n):
        indep.extend([s | (1 << u) for s in indep if (s & undir[u]) == 0])
    cov_indep = []
    for K in indep:
        if K == 0: continue
        c = 0
        tmp = K
        while tmp:
            b = tmp & -tmp
            c |= nplus[b.bit_length() - 1]
            tmp ^= b
        cov_indep.append((K, c))

    okp = [False] * (1 << n)
    okp[0] = True
    for mask in range(1, 1 << n):
        # Check all proper subsets of size |mask|-1
        all_sub = True
        tmp = mask
        while tmp:
            b = tmp & -tmp
            if not okp[mask ^ b]:
                all_sub = False
                break
            tmp ^= b
        if not all_sub:
            continue
        # Check if mask itself has an OK
        for K, c in cov_indep:
            if (K & mask) == K and (c & mask) == mask:
                okp[mask] = True
                break
    for mask in range(1 << (n - 1)):
        if okp[mask] and okp[full ^ mask]:
            return True
    return False

def audit_N7_star():
    """
    Construct Paley-7 (QR_7: i -> j iff (j - i) mod 7 in {1, 2, 4}) and check deleting one arc,
    and check the unique 7-vertex oriented non-tournament non-Two-OKP digraph N_7^*!
    Wait: in Paley-7, every arc is equivalent under Aut(QR_7). Let's check Paley-7 minus one arc!
    """
    n = 7
    qr = {1, 2, 4}
    paley7 = [0]*n
    for i in range(n):
        for j in range(n):
            if i != j and ((j - i) % 7) in qr:
                paley7[i] |= (1 << j)
    print("Paley-7 is Two-OKP:", is_two_okp(n, paley7))
    # Delete arc 0 -> 1 from Paley-7
    p7_minus = list(paley7)
    p7_minus[0] &= ~(1 << 1)
    print("Paley-7 minus (0->1) is Two-OKP:", is_two_okp(n, p7_minus))

    # Find N_7^*: a 7-vertex oriented digraph with 1 non-edge that is NOT Two-OKP!
    # In fact, check all 1-non-edge oriented digraphs on 7 vertices? No, Paley-7 has 21 arcs,
    # let's check reversing 1 arc + deleting 1 arc from Paley-7, or just check the 7-tournaments that are non-Two-OKP!
    # Wait: how many 7-tournaments are non-Two-OKP? Only Paley-7? No, let's check reversing 1 arc of Paley-7!
    p7_rev = list(paley7)
    p7_rev[0] &= ~(1 << 1)
    p7_rev[1] |= (1 << 0)
    print("Paley-7 with 1 arc reversed is Two-OKP:", is_two_okp(n, p7_rev))
    # Check deleting any arc from p7_rev!
    found_n7star = None
    for u in range(n):
        for v in range(n):
            if (p7_rev[u] >> v) & 1:
                g = list(p7_rev)
                g[u] &= ~(1 << v)
                if not is_two_okp(n, g):
                    found_n7star = (u, v, g)
                    break
        if found_n7star:
            break
    if found_n7star:
        u, v, g = found_n7star
        print(f"Found N_7^* (from Paley-7 rev (0->1) minus ({u}->{v}))! Non-Two-OKP confirmed!")
        # Check that it has a UNIQUE non-edge {u, v}, and check its WLQK!
        non_edges = [(i, j) for i in range(n) for j in range(i+1, n)
                     if not ((g[i] >> j) & 1) and not ((g[j] >> i) & 1)]
        print("  Non-edges of N_7^*:", non_edges)
        qks = all_qks(n, g)
        t, _, _ = exact_wlqk_lp(n, qks)
        print(f"  N_7^* t_WLQK = {t}, #QKs = {len(qks)}")
    else:
        print("Did not find N_7^* via 1-rev + 1-del from Paley-7.")

def audit_51():
    """
    Audit Theorem 2.5: Universal (5, 1) closure on H_tilde(5, 1).
    Vertices: 0=u*, 1=a*, 2..6=B (5-tournament), 7=m (single vertex in M^-).
    u* -> a*, m -> u*.
    Between B (5 vertices) and m: 3^5 = 243 attachments.
    Wait: in Theorem 2.5, is a* -> m ALWAYS present?
    Let's check BOTH a* -> m present AND absent (with d^-(m) >= 1 from SC: if a* !-> m then some b -> m)!
    Actually, in a 5-tournament B, there are 12 non-isomorphic 5-tournaments.
    12 * 243 = 2,916!! That's EXACTLY Lane 269's count 2,916!!
    """
    # Generate all 12 non-isomorphic 5-tournaments
    t5_reps = []
    seen = set()
    edges = [(i, j) for i in range(5) for j in range(i+1, 5)]
    for mask in range(1 << 10):
        adj5 = [0]*5
        for idx, (i, j) in enumerate(edges):
            if (mask >> idx) & 1: adj5[i] |= (1 << j)
            else: adj5[j] |= (1 << i)
        # Canonicalize by min over 5! perms
        best = None
        for p in itertools.permutations(range(5)):
            code = 0
            bit = 0
            for i in range(5):
                for j in range(i+1, 5):
                    if (adj5[p[i]] >> p[j]) & 1:
                        code |= (1 << bit)
                    bit += 1
            if best is None or code < best:
                best = code
        if best not in seen:
            seen.add(best)
            t5_reps.append(adj5)
    print(f"Generated {len(t5_reps)} non-isomorphic 5-tournaments (expected 12)")

    fails_unconstrained_aM1 = 0
    fails_uM_aM1 = 0
    fails_uM_aM0 = 0
    c_uM = [1, 0, 0, 0, 0, 0, 0, 1] # w(u*) + w(m) <= 1/2
    tested = 0
    for adj5 in t5_reps:
        for bm in itertools.product((0, 1, 2), repeat=5):
            tested += 1
            # Case a* -> m present
            n = 8
            adj = [0]*n
            adj[0] |= (1 << 1)
            adj[7] |= (1 << 0)
            adj[1] |= (1 << 7)
            for i in range(5):
                for j in range(5):
                    if (adj5[i] >> j) & 1:
                        adj[2+i] |= (1 << (2+j))
            for i in range(5):
                if bm[i] == 1: adj[2+i] |= (1 << 7)
                elif bm[i] == 2: adj[7] |= (1 << (2+i))
            qks_0 = [(q, c) for (q, c) in all_qks(n, adj) if not ((q >> 1) & 1)]
            t_u, _, _ = exact_wlqk_lp(n, qks_0)
            if t_u < Fraction(1, 2):
                fails_unconstrained_aM1 += 1
                t_c, _, _ = exact_lp_with_constraint(n, qks_0, [(c_uM, Fraction(1, 2))])
                if t_c < Fraction(1, 2):
                    fails_uM_aM1 += 1
            # Also check a* !-> m (when at least one b -> m so d^-(m) >= 1)
            if 1 in bm:
                adj0 = list(adj)
                adj0[1] &= ~(1 << 7)
                qks_00 = [(q, c) for (q, c) in all_qks(n, adj0) if not ((q >> 1) & 1)]
                t_c0, _, _ = exact_lp_with_constraint(n, qks_00, [(c_uM, Fraction(1, 2))])
                if t_c0 < Fraction(1, 2):
                    fails_uM_aM0 += 1
    print(f"H_tilde(5,1) tested={tested}: unconstrained_fails(aM=1)={fails_unconstrained_aM1}, under w(u*)+w(m)<=1/2 fails(aM=1)={fails_uM_aM1}, fails(aM=0, d^-(m)>=1)={fails_uM_aM0}")

def probe_T3_S_cyclic():
    """
    Probe T3 u S with the cyclic configuration h1 -> y -> h2 -> h3 -> y!
    Vertices: 0=h1, 1=h2, 2=h3 (T3: 0->1, 0->2, 1->2), 3=y, 4..n-1 = S\{y}.
    Test with S = C3 (n=6), S = T5/regular5 (n=8), S = Paley-7 (n=10).
    """
    rng = random.Random(271)
    for s_size in (4, 5, 7):
        n = 3 + s_size
        min_t = Fraction(1)
        min_ratio = Fraction(10)
        target = Fraction(n + 1, 2 * n)
        for trial in range(50):
            adj = [0]*n
            # T3
            adj[0] |= (1<<1) | (1<<2)
            adj[1] |= (1<<2)
            # Cyclic config with y = 3: h1 -> y -> h2 -> h3 -> y
            adj[0] |= (1<<3)
            adj[3] |= (1<<1)
            adj[2] |= (1<<3)
            # S = 3..n-1 tournament (use Paley-7 for s_size=7 on first 25 trials)
            if s_size == 7 and trial < 25:
                qr = {1, 2, 4}
                for i in range(7):
                    for j in range(7):
                        if i != j and ((j - i) % 7) in qr:
                            adj[3+i] |= (1 << (3+j))
            else:
                for i in range(s_size):
                    for j in range(i+1, s_size):
                        if rng.randrange(2): adj[3+i] |= (1 << (3+j))
                        else: adj[3+j] |= (1 << (3+i))
            # Random oriented/non-edge between H and S\{y}
            for h in range(3):
                for s in range(4, n):
                    r = rng.randrange(3)
                    if r == 0: adj[h] |= (1 << s)
                    elif r == 1: adj[s] |= (1 << h)
            qks = all_qks(n, adj)
            t, _, _ = exact_wlqk_lp(n, qks)
            if t < min_t:
                min_t = t
                min_ratio = t / target
        print(f"T3 u S_{s_size} (n={n}) cyclic config (50 trials): min_t={min_t}, target={target}, min_ratio={min_ratio}")

if __name__ == "__main__":
    audit_N7_star()
    audit_51()
    probe_T3_S_cyclic()
