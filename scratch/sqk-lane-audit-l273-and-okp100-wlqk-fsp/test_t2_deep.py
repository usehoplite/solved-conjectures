import random
from fractions import Fraction

# 1. Check whether ANY vertex v in T can be prevented from being in a QK
# without its in-neighbors covering >= half of T!
# Specifically, test structured adversarial constructions on QR7:
qr7 = [0]*7
for i in range(7):
    for d in (1, 2, 4):
        qr7[i] |= 1 << ((i + d) % 7)

def all_qks(adj, n):
    sym = [0]*n
    for u in range(n):
        sym[u] |= (1 << u) | adj[u]
        for v in range(n):
            if (adj[v] >> u) & 1:
                sym[u] |= (1 << v)
    full = (1 << n) - 1
    qks = []
    def bt(v, qmask, forbid, cov1):
        if v == n:
            if qmask == 0:
                return
            cov2 = cov1
            m = cov1
            while m:
                lsb = m & -m
                idx = lsb.bit_length() - 1
                cov2 |= adj[idx]
                m ^= lsb
            if cov2 == full:
                qks.append((qmask, cov1))
            return
        if not ((forbid >> v) & 1):
            bt(v+1, qmask | (1<<v), forbid | sym[v], cov1 | (1<<v) | adj[v])
        bt(v+1, qmask, forbid, cov1)
    bt(0, 0, 0, 0)
    return qks

# Test construction: can we add a gadget X (n=10..12) so that Q \cap T = empty for ALL Q,
# yet |N^+[Q] \cap T| <= 3?
# Try: add a source x -> {0,1,2}, and for v in {3,4,5,6}, try to block v with a C3 or tournament.
# Wait: if x is a source, x is in every QK. To block v in {3,4,5,6} from joining x in QK,
# we just need v -> x! Wait: if v -> x, x is NOT a source!
# To force x in QK while v -> x, x must be the ONLY way to 2-cover some gadget Y?
# Let's test random + evolutionary search with objective:
# minimize (max_{Q in QK} |N^+[Q] cap T|) directly!
rng = random.Random(999)
Tmask = 127
best_unif = 7
best_graph = None

for n in [8, 9, 10, 11]:
    for trial in range(40):
        adj = list(qr7) + [0]*(n - 7)
        # Start with a source-like vertex 7 pointing to {0,1,2} and {3,4,5,6} pointing to 7
        adj[7] |= (1<<0) | (1<<1) | (1<<2)
        for v in (3, 4, 5, 6):
            adj[v] |= (1<<7)
        for u in range(7, n):
            for v in range(n):
                if u == v: continue
                if u == 7 and v < 7: continue
                if rng.random() < 0.35:
                    adj[u] |= (1<<v)
        qks = all_qks(adj, n)
        cur_score = (max((c & Tmask).bit_count() for _, c in qks), sum(1 for q, _ in qks if q & Tmask))
        for step in range(200):
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u == v or (u < 7 and v < 7): continue
            adj[u] ^= (1<<v)
            qks = all_qks(adj, n)
            sc = (max((c & Tmask).bit_count() for _, c in qks), sum(1 for q, _ in qks if q & Tmask))
            if sc <= cur_score or rng.random() < 0.02:
                cur_score = sc
                if sc[0] < best_unif:
                    best_unif = sc[0]
                    best_graph = (n, list(adj), sc, len(qks))
            else:
                adj[u] ^= (1<<v)

print(f"Targeted QR7 search (160 restarts x 200 steps, n=8..11): best max_unif = {best_unif}/7")
if best_graph:
    print("  COUNTEREXAMPLE FOUND:", best_graph)
else:
    print("  ZERO counterexamples below 4/7 found!")

# 2. Now test Target 2B: Classify 7-vertex tournaments under Theorem 2.20!
# On a tournament, OKP <=> acyclic <=> transitive!
# Let's check for a 7-vertex tournament T:
# What are the minimal k-step acyclic-remainder bad sets?
# Note: on a tournament, every independent set S_j is a singleton {v_j}.
# 0-step: T is transitive => bad set = empty.
# 1-step: pick v1, T1 = T \ N^+[v1] = N^-(v1). If T1 is transitive, bad set = N^+(v1).
# 2-step: pick v1, then v2 in N^-(v1), T2 = N^-(v1) \ N^+[v2]. If T2 is transitive, bad set = N^+(v1) u (N^-(v1) cap N^+(v2)).
# 3-step: etc.
def is_transitive(adj, mask):
    # A subtournament on mask is transitive iff no directed 3-cycle, equivalently out-degrees in mask are 0,1,...,k-1
    k = mask.bit_count()
    if k <= 2:
        return True
    seen = 0
    m = mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        d = (adj[v] & mask).bit_count()
        if (seen >> d) & 1:
            return False
        seen |= 1 << d
        m ^= lsb
    return True

def all_bad_sets_tourn(adj, n):
    # Compute minimal bad sets over all k-step acyclic-remainder peelings
    full = (1 << n) - 1
    bads = set()
    def dfs(rem, bad):
        if is_transitive(adj, rem):
            bads.add(bad)
            return
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            out_v = adj[v] & rem
            new_rem = rem & ~(out_v | (1 << v))
            dfs(new_rem, bad | out_v)
            m ^= lsb
    dfs(full, 0)
    # Keep inclusion-minimal bad sets
    bads = sorted(bads, key=lambda x: x.bit_count())
    minimal = []
    for b in bads:
        if not any((mb & b) == mb for mb in minimal):
            minimal.append(b)
    return minimal

def check_peeling_closes_all_w(bads, n):
    # Does there exist a convex combination of bads with every vertex covered <= 1/2?
    # Quick check 1: empty bad set
    if 0 in bads:
        return True, "0-step"
    # Quick check 2: two disjoint bad sets
    for i in range(len(bads)):
        for j in range(i+1, len(bads)):
            if (bads[i] & bads[j]) == 0:
                return True, "2-disjoint"
    # Quick check 3: use scipy.optimize.linprog if available, else simple MWU
    # Check uniform weight first: if min |B| > n/2, then CANNOT close uniform weight!
    min_sz = min(b.bit_count() for b in bads)
    if min_sz * 2 > n:
        return False, f"min_bad={min_sz}/{n}"
    # Try MWU to see if min_w max_B (1 - w(B)) >= 1/2 <=> max_mu min_v sum mu_B (1 - 1_{v in B}) >= 1/2
    # Equivalently min_mu max_v sum_{B ni v} mu_B <= 1/2
    # Use simple Hedge on vertices v to find worst w, or simplex!
    w = [1.0 / n] * n
    for _ in range(300):
        # Find bad set minimizing w(B)
        best_b = min(bads, key=lambda b: sum(w[i] for i in range(n) if (b >> i) & 1))
        val = sum(w[i] for i in range(n) if (best_b >> i) & 1)
        if val > 0.5001:
            return False, f"adv_w_bad={val:.4f}"
        # Increase weight on vertices in best_b
        tot = 0.0
        for i in range(n):
            if (best_b >> i) & 1:
                w[i] *= 1.15
            tot += w[i]
        w = [x / tot for x in w]
    return True, "LP-likely"

# Test on 5000 random 7-tournaments + QR7 + regular 7-tournaments!
rng2 = random.Random(777)
stats = {}
survivors = []
for trial in range(5000):
    adj = [0]*7
    for i in range(7):
        for j in range(i+1, 7):
            if rng2.random() < 0.5:
                adj[i] |= 1 << j
            else:
                adj[j] |= 1 << i
    bads = all_bad_sets_tourn(adj, 7)
    ok, reason = check_peeling_closes_all_w(bads, 7)
    stats[(ok, reason.split("=")[0])] = stats.get((ok, reason.split("=")[0]), 0) + 1
    if not ok and len(survivors) < 5:
        degs = sorted(x.bit_count() for x in adj)
        survivors.append((degs, reason, adj))

print("\n5000 random 7-tournaments under k-step Thm 2.20 peeling:")
for k, v in sorted(stats.items()):
    print(f"  {k}: {v}")
print("Sample survivors (score seq, reason):")
for s in survivors:
    print(" ", s[0], s[1])
