import itertools
import random
from fractions import Fraction

def compute_U(n, adj):
    U = []
    for v in range(n):
        r = (1 << v) | adj[v]
        for w in range(n):
            if (adj[v] >> w) & 1:
                r |= adj[w]
        U.append([u for u in range(n) if not ((r >> u) & 1)])
    return U

def is_source_free(n, adj):
    return all(any((adj[u] >> v) & 1 for u in range(n)) for v in range(n))

def alpha_le_2(n, adj):
    for a, b, c in itertools.combinations(range(n), 3):
        if not (((adj[a]>>b)&1) or ((adj[b]>>a)&1) or ((adj[a]>>c)&1) or ((adj[c]>>a)&1) or ((adj[b]>>c)&1) or ((adj[c]>>b)&1)):
            return False
    return True

def all_qks(n, adj, U):
    qks = []
    for v in range(n):
        if not U[v]:
            qks.append((v,))
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1):
                continue
            if not (set(U[u]) & set(U[v])):
                qks.append((u, v))
    return qks

def phi(adj, Q, p, m):
    cov = 0
    for q in Q:
        cov |= (1 << q) | adj[q]
    p_cov = sum(p[v] for v in range(len(p)) if (cov >> v) & 1)
    m_q = sum(m[v] for v in Q)
    return p_cov - m_q - Fraction(sum(p) - sum(m), 2)

def classify_4graph(adj, B):
    # Classify undirected underlying graph on 4 vertices B
    edges = 0
    degs = [0]*4
    for i in range(4):
        for j in range(i+1, 4):
            u, v = B[i], B[j]
            if ((adj[u]>>v)&1) or ((adj[v]>>u)&1):
                edges += 1
                degs[i] += 1; degs[j] += 1
    ds = tuple(sorted(degs))
    mapping = {
        (3,3,3,3): "K4",
        (2,2,3,3): "K4-e",
        (1,2,2,3): "Paw",
        (2,2,2,2): "C4",
        (1,1,2,2): "P4",
        (1,1,1,1): "2K2",
        (0,2,2,2): "K3+K1",
    }
    return mapping.get(ds, f"other_{ds}")

def test_multiproxy_bp2():
    rng = random.Random(20261205)
    # Test Multi-Proxy Simultaneous King-Set 50/50 Cover Theorem on |B_P|=2 (arbitrary |B| in {4,5,6})
    # Check exact theorem hypotheses & strict Phi > 0!
    tested = 0
    passed = 0
    b4_classes = {}
    for target_B in [4, 5, 6]:
        found = 0
        attempts = 0
        while found < 60 and attempts < 60000:
            attempts += 1
            n = target_B + rng.randint(1, 3)
            adj = [0]*n
            cut = rng.randint(1, n - 1)
            for u in range(n):
                for v in range(u + 1, n):
                    same = (u < cut and v < cut) or (u >= cut and v >= cut)
                    r = rng.random()
                    if same:
                        if r < 0.45: adj[u] |= 1<<v
                        elif r < 0.90: adj[v] |= 1<<u
                        else: adj[u] |= 1<<v; adj[v] |= 1<<u
                    else:
                        if r < 0.25: adj[u] |= 1<<v
                        elif r < 0.50: adj[v] |= 1<<u
                        elif r < 0.55: adj[u] |= 1<<v; adj[v] |= 1<<u
            if not is_source_free(n, adj) or not alpha_le_2(n, adj): continue
            U = compute_U(n, adj)
            B = [v for v in range(n) if U[v]]
            K = [v for v in range(n) if not U[v]]
            if len(B) != target_B: continue
            found += 1
            if target_B == 4:
                cls = classify_4graph(adj, B)
                b4_classes[cls] = b4_classes.get(cls, 0) + 1
            qks = all_qks(n, adj, U)
            qks_set = set(qks)
            # Pick B_P of size 2 and K_P subset K, M subset V\P
            b1, b2 = rng.sample(B, 2)
            B_P = [b1, b2]
            K_P = [k for k in K if rng.random() < 0.6]
            P = B_P + K_P
            p = [Fraction(0)]*n
            for v in P: p[v] = Fraction(rng.randint(1, 20))
            M = [v for v in range(n) if v not in P and rng.random() < 0.3]
            m = [Fraction(0)]*n
            for v in M: m[v] = Fraction(rng.randint(1, 50))
            K_noM = [k for k in K if k not in M]
            # Try to partition B_P into B1 (Type 1) and B2 (Type 2)
            B1, B2 = [], []
            y_choice = {}
            z_choice = {}
            can_apply = True
            for b in B_P:
                Ip = [u for u in P if u != b and not ((adj[b]>>u)&1) and not ((adj[u]>>b)&1)]
                if Ip:
                    if all(tuple(sorted((b, u))) in qks_set for u in Ip):
                        B1.append(b)
                    else:
                        can_apply = False
                else:
                    # I_P(b) == empty
                    # Check Type 1: exists y in V\M with {b,y} in Q(D)
                    ys = [y for y in range(n) if y != b and y not in M and tuple(sorted((b, y))) in qks_set]
                    if ys:
                        B1.append(b)
                        y_choice[b] = ys[0]
                    else:
                        # Check Type 2: K\M subset N[b] and exists z in U(b) cap N^-(b) cap (K\M)
                        if all(((adj[b]>>k)&1) or ((adj[k]>>b)&1) for k in K_noM):
                            zs = [z for z in U[b] if ((adj[z]>>b)&1) and z in K_noM]
                            if zs:
                                B2.append(b)
                                z_choice[b] = zs[0]
                            else:
                                can_apply = False
                        else:
                            can_apply = False
            if can_apply:
                tested += 1
                X_prime = list(dict.fromkeys(K_P + B1 + [z_choice[b] for b in B2]))
                w = {x: p[x] for x in X_prime}
                for b in B2:
                    w[z_choice[b]] = w.get(z_choice[b], Fraction(0)) + p[b]
                tot = sum(w.values())
                nu = {}
                for x in X_prime:
                    if w[x] == 0: continue
                    Ix = [y for y in X_prime if y != x and not ((adj[x]>>y)&1) and not ((adj[y]>>x)&1)]
                    if not Ix:
                        Q = (x,) if x in K else tuple(sorted((x, y_choice[x])))
                    else:
                        best_y = max(Ix, key=lambda y: sum(w[u] for u in Ix if u == y or ((adj[y]>>u)&1)))
                        Q = tuple(sorted((x, best_y)))
                    assert Q in qks_set, f"Invalid Q={Q}"
                    assert all(m[v] == 0 for v in Q), f"Q={Q} hits M!"
                    nu[Q] = nu.get(Q, Fraction(0)) + w[x] / tot
                val = sum(pr * phi(adj, Q, p, m) for Q, pr in nu.items())
                assert val > 0, f"Theorem failed! val={val}"
                passed += 1
    print(f"Multi-Proxy Simultaneous King-Set 50/50 Cover on |B_P|=2: {passed}/{tested} STRICT PASS (Phi > 0, 0 fails)")
    print(f"|B|=4 underlying graph classes sampled: {b4_classes}")

def test_k1_w0_2qk():
    # Test constructive K_1 + W_0 2-QK cover on Delta^-<=2 SC digraphs
    rng = random.Random(2026)
    for n in [7, 9, 11]:
        tot = 200
        hit_pure = 0 # N^+(W_0) cap K_1 == empty
        hit_drop = 0 # Q_1 = W_0 U (K_1 \ N^+(W_0)) is a valid 2-QK partner
        for _ in range(tot):
            # gen 2-in-reg ori SC
            while True:
                adj = [0]*n; inn = [0]*n; ok = True
                for v in range(n):
                    cand = [u for u in range(n) if u != v and not ((adj[v]>>u)&1)]
                    if len(cand) < 2: ok = False; break
                    u1, u2 = rng.sample(cand, 2)
                    inn[v] = (1<<u1)|(1<<u2)
                    adj[u1] |= 1<<v; adj[u2] |= 1<<v
                if not ok: continue
                # check SC
                vis = 1; q = [0]
                while q:
                    u = q.pop(); m = adj[u] & ~vis
                    while m:
                        v = (m & -m).bit_length() - 1; m &= m-1; vis |= 1<<v; q.append(v)
                if vis != (1<<n)-1: continue
                vis = 1; q = [0]
                while q:
                    u = q.pop(); m = inn[u] & ~vis
                    while m:
                        v = (m & -m).bit_length() - 1; m &= m-1; vis |= 1<<v; q.append(v)
                if vis == (1<<n)-1: break
            # Find all QKs with acyclic R_0
            full = (1<<n)-1
            qks = []
            def dfs(s, Q, cov):
                if Q:
                    r2 = cov; t = cov
                    while t:
                        u = (t & -t).bit_length() - 1; t &= t-1; r2 |= adj[u]
                    if r2 == full: qks.append((Q, cov))
                for u in range(s, n):
                    if (adj[u] & Q) or (inn[u] & Q): continue
                    dfs(u+1, Q|(1<<u), cov|(1<<u)|adj[u])
            dfs(0, 0, 0)
            found_pure = False; found_drop = False
            for Q0, cov0 in qks:
                R0 = full & ~cov0
                # Check if R0 is acyclic and compute its unique kernel K1 top-down
                rem = R0; order = []
                while rem:
                    rm = 0; t = rem
                    while t:
                        v = (t & -t).bit_length() - 1; t &= t-1
                        if (inn[v] & rem) == 0: rm |= 1<<v; order.append(v)
                    if not rm: break
                    rem &= ~rm
                if rem: continue # not acyclic
                K1 = 0
                for v in order:
                    if (inn[v] & K1) == 0: K1 |= 1<<v
                # Try extending K1 inside N^+(Q0) \ N^+[K1]
                NK1 = K1
                t = K1
                while t: u = (t & -t).bit_length() - 1; t &= t-1; NK1 |= adj[u]
                Y = (cov0 & ~Q0) & ~NK1
                # Find any QK W0 of D[Y] (just greedy Chvatal-Lovasz or small search)
                # Check if pure (Y \ N^-(K1)) works
                K1_in = 0
                t = K1
                while t: u = (t & -t).bit_length() - 1; t &= t-1; K1_in |= inn[u]
                Y_pure = Y & ~K1_in
                # Check all indep sets W0 of Y_pure
                Y_list = [v for v in range(n) if (Y_pure >> v) & 1]
                def find_W(idx, W, Wcov):
                    nonlocal found_pure
                    if found_pure: return
                    Q1 = K1 | W
                    cov1 = NK1 | Wcov
                    if (cov0 | cov1) == full:
                        r2 = cov1; t = cov1
                        while t: u = (t & -t).bit_length() - 1; t &= t-1; r2 |= adj[u]
                        if r2 == full:
                            found_pure = True; return
                    for i in range(idx, len(Y_list)):
                        u = Y_list[i]
                        if (adj[u] & W) or (inn[u] & W): continue
                        find_W(i+1, W|(1<<u), Wcov|(1<<u)|adj[u])
                find_W(0, 0, 0)
                if found_pure: break
            if found_pure: hit_pure += 1
        print(f"n={n} (200 2-in-reg ori SC): pure K1+W0 (zero drop) 2-QK cover = {hit_pure}/{tot}")

test_multiproxy_bp2()
test_k1_w0_2qk()
