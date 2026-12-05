from fractions import Fraction
import random

def is_sc(n, adj):
    full = (1 << n) - 1
    for s in range(n):
        vis = 1 << s
        q = [s]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                vis |= lsb
                q.append(v)
                nxt ^= lsb
        if vis != full:
            return False
    return True

def analyze_n8(adj, w):
    n = 8
    full = (1 << n) - 1
    np = [(1 << v) | adj[v] for v in range(n)]
    r2 = [0] * n
    for v in range(n):
        m = np[v]; x = m
        while m:
            lsb = m & -m; u = lsb.bit_length() - 1
            x |= adj[u]; m ^= lsb
        r2[v] = x
    G = [0] * n
    for u in range(n):
        for v in range(n):
            if u != v and not ((adj[u] >> v) & 1) and not ((adj[v] >> u) & 1):
                G[u] |= (1 << v)
    def wsum(mask):
        s = 0; m = mask
        while m:
            lsb = m & -m; s += w[lsb.bit_length() - 1]; m ^= lsb
        return s
    W = sum(w)
    # Find lex maximizer IS J*
    best_key = (-1, -1)
    best_J = None
    best_np = 0
    best_r2 = 0
    for u in range(n):
        k = (wsum(np[u]), bin(np[u]).count('1'))
        if k > best_key:
            best_key, best_J, best_np, best_r2 = k, (u,), np[u], r2[u]
    for u in range(n):
        for v in range(u + 1, n):
            if (G[u] >> v) & 1:
                c = np[u] | np[v]
                k = (wsum(c), bin(c).count('1'))
                if k > best_key:
                    best_key, best_J, best_np, best_r2 = k, (u, v), c, r2[u] | r2[v]
    if best_r2 == full:
        return True, 1.0, "J*_QK", None
    # U = full ^ best_r2
    U = full ^ best_r2
    U_verts = [v for v in range(n) if (U >> v) & 1]
    # pick w-maximizing king u* of D[U]
    best_u = max(U_verts, key=lambda u: (wsum(np[u] & U), bin(np[u] & U).count('1')))
    # check all King-Repair pairs {u*, b} for b in N_G(u*) that are QKs
    ng = G[best_u]
    best_kr = 0
    kr_qks = 0
    m = ng
    while m:
        lsb = m & -m; b = lsb.bit_length() - 1
        if (r2[best_u] | r2[b]) == full:
            kr_qks += 1
            val = wsum(np[best_u] | np[b])
            if val > best_kr:
                best_kr = val
        m ^= lsb
    return False, best_kr / W, f"|U|={len(U_verts)},|B|={bin(ng).count('1')},kr_qks={kr_qks}", (best_u, best_J, U_verts)

# Generate random 8v oriented SC alpha=2 digraphs specifically biased toward non-QK J*!
# Build directly in the 6-tuple shape: u*=0, B={1,2,3} (C3), A={4..}, M-={..}
rng = random.Random(999)
non_qk_hits = 0
kr_fails = 0
min_kr = 2.0
fail_examples = []

for trial in range(5000):
    # pick one of the 6 shapes for (|B_all|, |A|, |M-|)
    shape = rng.choice([(3,3,1), (3,2,2), (3,1,3), (4,2,1), (4,1,2), (5,1,1)])
    nb, na, nm = shape
    # u* = 0, B = 1..nb, A = nb+1..nb+na, M = nb+na+1..7
    B = list(range(1, 1 + nb))
    A = list(range(1 + nb, 1 + nb + na))
    M = list(range(1 + nb + na, 8))
    adj = [0] * 8
    # u* -> A, M -> u*, u* non-adj B
    for a in A: adj[0] |= (1 << a)
    for m in M: adj[m] |= (1 << 0)
    # B is a tournament containing C3 on 1,2,3
    adj[1] |= (1 << 2); adj[2] |= (1 << 3); adj[3] |= (1 << 1)
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            u, v = B[i], B[j]
            if u <= 3 and v <= 3: continue
            if rng.random() < 0.5: adj[u] |= (1 << v)
            else: adj[v] |= (1 << u)
    # Remaining pairs among A u B u M: keep G triangle-free!
    # Notice B is already a clique in D (indep in G), u* is adj to A and M, non-adj to B.
    # To keep G triangle-free: for any non-edge (x, y) in G, they cannot have a common non-neighbor!
    # Simple: assign random orientation or non-edge, checking no triangle in G!
    G = [0] * 8
    for b in B:
        G[0] |= (1 << b); G[b] |= (1 << 0)
    pairs = []
    verts_rest = B + A + M
    for i in range(len(verts_rest)):
        for j in range(i + 1, len(verts_rest)):
            u, v = verts_rest[i], verts_rest[j]
            if u in B and v in B: continue
            pairs.append((u, v))
    rng.shuffle(pairs)
    for u, v in pairs:
        can_nonedge = ((G[u] & G[v]) == 0)
        r = rng.random()
        if can_nonedge and r < 0.25:
            G[u] |= (1 << v); G[v] |= (1 << u)
        else:
            # bias A -> B so A can be J* covering B!
            if u in B and v in A and rng.random() < 0.8:
                adj[v] |= (1 << u)
            elif u in A and v in B and rng.random() < 0.8:
                adj[u] |= (1 << v)
            elif rng.random() < 0.5:
                adj[u] |= (1 << v)
            else:
                adj[v] |= (1 << u)
    if not is_sc(8, adj):
        continue
    # Try biased weights (high on A, B, M, low on u*)
    for _ in range(3):
        w = [rng.choice([0, 1, 2, 5]) for _ in range(8)]
        w[0] = rng.choice([0, 0, 1])
        if sum(w) == 0: w[1] = 1
        is_qk, kr_ratio, info, meta = analyze_n8(adj, w)
        if not is_qk:
            non_qk_hits += 1
            if kr_ratio < min_kr:
                min_kr = kr_ratio
            if kr_ratio < 0.5:
                kr_fails += 1
                if len(fail_examples) < 5:
                    fail_examples.append((shape, kr_ratio, info, adj, w, meta))

print(f"Non-QK J* hits on n=8 oriented SC alpha=2: {non_qk_hits}")
print(f"King-Repair {{u*, b}} < 1/2 fails: {kr_fails}/{non_qk_hits}, min_kr = {min_kr:.4f}")
for ex in fail_examples:
    print(f"  FAIL: shape={ex[0]}, kr={ex[1]:.4f}, {ex[2]}, w={ex[4]}, meta={ex[5]}, adj={ex[3]}")
