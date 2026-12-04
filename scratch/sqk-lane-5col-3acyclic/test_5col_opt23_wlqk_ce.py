from fractions import Fraction

# Try to build a 5-colorable digraph where the Optimal-Thm-2.3 family has WLQK = 2/5 < 1/2!
# Vertices:
#   v_0..v_4 (col 0..4), weight 1/5 each
#   x_0..x_4 (col 0..4), weight 0 each; x_i -> v_j for all j != i (so N^+[C_i U C_j] covers all v_0..v_4!)
#   u_{ij} (10 vertices, 0<=i<j<=4), weight 0 each.
# Wait: we need for each pair (i,j):
#   W_{ij} = V \ N^+[C_i U C_j] contains NO v_a, and every Q_W in Q(D[W_{ij}]) dominates C_i U C_j
#   (or at least dominates v_i, v_j? Wait: if Q_W dominates v_i, v_j, x_i, x_j, then K' doesn't use them;
#    even better, if Q_W ONLY has out-neighbors in {v_i, v_j} among {v_0..v_4}, then Q_W U K' can only
#    cover v_i, v_j among {v_0..v_4} AS LONG AS K' has no arcs to v_a for a not in {i,j}!)
# WAIT A SECOND!
# If v_0..v_4 is an INDEPENDENT set (no arcs among v_0..v_4), and x_i -> v_a for a != i,
# then if u_{ij} -> x_i, x_j (and u_{ij} has NO arcs to v_a for a not in {i,j}),
# then x_i, x_j are in N^+(Q_W), so K' subset A \ N^+(Q_W) does NOT contain x_i or x_j!
# So K' ONLY contains vertices from {v_i, v_j} (which have NO arcs to other v_a!) and u_{ab}'s (which have NO arcs to v_a for a not in {a,b})!
# WHOA!! CHECK THAT!!
# We don't even need u_{ij} to dominate v_i, v_j! We ONLY need u_{ij} to dominate x_i, x_j!
# Wait: what if u_{ab} in C_i U C_j has arcs to v_a, v_b? Then if u_{ab} is in K', it doesn't have arcs to v_a either if u_{ab} ONLY has arcs to x_a, x_b!!
# OH!! MY!! GOD!!
# MAKE u_{ij} HAVE ARCS ONLY TO x_i, x_j (NO ARCS TO ANY v_a AT ALL)!!
# Wait: then for EVERY pair (i, j):
#   - x_i -> v_a for all a != i; x_j -> v_a for all a != j.
#   - So ALL v_0..v_4 are in N^+[C_i U C_j]! Hence W_{ij} contains NO v_a!
#   - Also make x_i -> x_a? No, then x_a isn't in W_{ij} either!
#   - Wait: make x_i -> x_a for all a != i (digons or tournament? Tournament T_5 on x_0..x_4? Wait: in T_5, x_i U x_j might miss one x_k, so just use digons OR 10 vertices x_{ij}!).
#   - Even simpler: let's check ORIENTED (no digons)!
#     Suppose we have v_0..v_4 (col 0..4), and x_0..x_4 (col 0..4), and u_0..u_4?
#     Wait: if x_i -> v_a for ALL a != i, then for EVERY pair (i, j), v_0..v_4 are ALL in N^+[C_i U C_j]!
#     What about x_k (k not in {i, j})? If x_k is in W_{ij}, then x_k could be in Q_W and cover ALL v_a!!
#     So we MUST prevent x_k from being in W_{ij} (or prevent x_k from being in Q_W)!
#     If x_0..x_4 has ALL digons (complete symmetric K_5^*), then x_k is in N^+[x_i U x_j], so NO x_k is in W_{ij}!
#     Even WITHOUT digons: make TWO copies or a small tournament? Wait: in a 5-vertex tournament T_5,
#     every pair (i, j) at distance 1 misses ONE vertex x_k, so x_k WOULD be in W_{ij}!
#     To prevent x_k from being in W_{ij} WITHOUT digons: just add a vertex y_i (col i) with y_i -> x_a for all a != i!
#     Wait: if y_i -> x_a for all a != i, then x_k is in N^+(y_i) subset N^+(C_i), so NO x_k is in W_{ij}!!
#     And y_i has NO arcs to any v_a, so even if y_k is in W_{ij}, y_k covers NO v_a!!
#     AND to prevent x_i, x_j from being in K': add u_{ij} (col k not in {i,j}) with u_{ij} -> x_i, x_j,
#     and make u_{ij} a SOURCE of D[W_{ij}] (no arcs into u_{ij} from anywhere, or just from outside C_i U C_j)!
#     Wait: if we want D to be SOURCE-FREE too, we can add arcs from v_a -> u_{ij} (no, v_a is in C_a; if a not in {i,j}, v_a -> u_{ij} is fine, wait v_a is not in W_{ij}!)!

# Let's test this exact ORIENTED, SOURCE-FREE 5-colorable digraph right now!
# Vertices:
#   v[0..4] : col 0..4 (ids 0..4)
#   x[0..4] : col 0..4 (ids 5..9)
#   y[0..4] : col 0..4 (ids 10..14)
#   u[0..9] : one for each pair (i,j), col = first k not in {i,j} (ids 15..24) -- wait 25 vertices is fine if we check W_{ij} directly!
# Wait: can we do it with ONLY 15 vertices (no y, just x_i -> v_a for a!=i, and u_k -> x_a for all a!=k)?!
# CHECK 15 VERTICES!!
#   v[0..4] (col 0..4): no out-arcs to v, x; arcs v[a] -> u[b] for a != b? Wait if v[i] -> u[k], then u[k] is NOT in W_{ij}!
#   NO! Don't put arcs from C_i U C_j to u_{ij}!
#   Can we do 15 vertices with u[0..4] (col 0..4) where u[k] -> x[a] for all a != k?
#   YES!! Because for ANY pair (i, j), pick ANY k not in {i, j}: u[k] has col k not in {i, j}, AND u[k] -> x[i] and u[k] -> x[j]!!
#   And if NO vertex of C_i U C_j has an arc to u[k], then u[k] is in W_{ij}!
#   Wait: u[i] and u[j] ARE in C_i U C_j, so we just make NO arcs between u's (or u[a] -> x[b] ONLY)!
#   WAIT A SECOND!!
#   IF u[0..4] HAS NO IN-ARCS FROM ANYWHERE EXCEPT v[a]?! No, if v[i] -> u[k], then u[k] is in N^+(C_i)!
#   Wait: if we don't care about source-free (Plain WLQK allows sources!), u[0..4] can be sources!
#   And if we DO want source-free: we have 3 colors outside {i, j}, say k1, k2, k3; give u[k1] -> u[k2] -> u[k3] -> u[k1] (a tournament T_5 on u[0..4]!),
#   wait: then u[i] -> u[k] for two k's, so at least ONE k not in {i, j} might still have no in-arc from {u[i], u[j]}?
#   In T_5, u[i] and u[j] together have out-neighbors covering 2 or 3 of the other 3 vertices — if we use 10 u_{ij}'s, u_{ij} can receive an arc from v_k (k not in {i,j})!
#   Wait: v_k is NOT in C_i U C_j, so v_k -> u_{ij} does NOT remove u_{ij} from W_{ij}, AND v_k is NOT in W_{ij} (since x_i -> v_k)!
#   SO u_{ij} IS A SOURCE IN D[W_{ij}] EVEN THOUGH D IS SOURCE-FREE!!

# Let's build the 15-vertex (with sources) AND 20-vertex (source-free) versions and check BOTH!

def check_digraph(name, n, col, arcs, weights):
    out = [0]*n
    inn = [0]*n
    for u, v in arcs:
        assert u != v and col[u] != col[v], f"Bad arc {(u,v)} cols {col[u]},{col[v]}"
        assert not ((out[v] >> u) & 1), f"Digon {(u,v)}!"
        out[u] |= (1 << v)
        inn[v] |= (1 << u)
    full = (1 << n) - 1
    sf = all(inn[v] != 0 for v in range(n))
    def closed_out(S):
        r = S
        for v in range(n):
            if (S >> v) & 1: r |= out[v]
        return r
    def enum_sub_qks(mask):
        verts = [v for v in range(n) if (mask >> v) & 1]
        res = []
        def dfs(idx, cur, forbid):
            if idx == len(verts):
                n1 = closed_out(cur) & mask
                n2 = closed_out(n1) & mask
                if n2 == mask: res.append(cur)
                return
            v = verts[idx]
            dfs(idx+1, cur, forbid)
            if not ((forbid >> v) & 1):
                dfs(idx+1, cur | (1<<v), forbid | out[v] | inn[v] | (1<<v))
        dfs(0, 0, 0)
        return res
    def enum_out_kernels(mask):
        verts = [v for v in range(n) if (mask >> v) & 1]
        res = []
        def dfs(idx, cur, forbid):
            if idx == len(verts):
                if (closed_out(cur) & mask) == mask: res.append(cur)
                return
            v = verts[idx]
            dfs(idx+1, cur, forbid)
            if not ((forbid >> v) & 1):
                dfs(idx+1, cur | (1<<v), forbid | out[v] | inn[v] | (1<<v))
        dfs(0, 0, 0)
        return res

    C = [0]*5
    for i in range(n): C[col[i]] |= (1 << i)
    fam = set()
    for i in range(5):
        for j in range(i+1, 5):
            A = C[i] | C[j]
            W = full & ~closed_out(A)
            qws = enum_sub_qks(W)
            for qw in qws:
                remA = A & ~closed_out(qw)
                for k in enum_out_kernels(remA):
                    fam.add(qw | k)
    max_w = Fraction(0)
    for q in fam:
        cov = closed_out(q)
        wt = sum(weights[v] for v in range(n) if (cov >> v) & 1)
        if wt > max_w: max_w = wt
    print(f"{name}: n={n}, oriented=True, source_free={sf}, |Opt-Thm23|={len(fam)}, max w(N^+[Q]) in Opt-Thm23 = {max_w}")

# Version 1: 15 vertices (with sources u_0..u_4):
# v: 0..4, x: 5..9, u: 10..14 (cols 0..4 each)
# x_i -> v_a (a != i)
# u_k -> x_a (a != k)
# Wait: what about x_k in W_{ij}? Since x_i does NOT have arc to x_k, x_k IS in W_{ij}!
# And u_k -> x_k is FALSE, wait: u_l -> x_k (for l != k) IS true, so in W_{ij}, u_{k1}, u_{k2}, u_{k3} are ALL sources of D[W_{ij}]!
# So Q_W MUST contain {u_{k1}, u_{k2}, u_{k3}}! And they dominate ALL x_0..x_4 (including x_{k1}, x_{k2}, x_{k3})!
# So Q_W CANNOT contain ANY x_k!!
# WAIT A SECOND!! THAT'S ONLY 15 VERTICES!!
arcs15 = []
for i in range(5):
    for a in range(5):
        if a != i:
            arcs15.append((5 + i, a))      # x_i -> v_a
            arcs15.append((10 + i, 5 + a)) # u_i -> x_a
col15 = [i % 5 for i in range(15)]
w15 = [Fraction(1, 5)]*5 + [Fraction(0)]*10
check_digraph("15v-5col-sources", 15, col15, arcs15, w15)

# Version 2: Make it SOURCE-FREE by adding v_i -> u_i? No, same color!
# Add arcs from v_a -> u_b? If v_a -> u_b (a != b), then u_b is in N^+(C_a), so for pair (i, j) with a in {i,j}, u_b is removed from W_{ij}!
# Wait: if we have 10 vertices u_{ij} (ids 10..19) where col(u_{ij}) = k (first k not in {i,j}):
#   u_{ij} -> x_a for ALL a != col(u_{ij}) (so u_{ij} dominates x_i, x_j, and the other 2 x's!)
#   v_k -> u_{ij} (where k is ONE of the other two colors not in {i, j, col(u_{ij})}!)
#   Wait: then v_k is NOT in C_i U C_j, so u_{ij} IS in W_{ij}, AND v_k is NOT in W_{ij} (since x_i -> v_k),
#   so u_{ij} has in-degree 0 in D[W_{ij}] (a source of D[W_{ij}]!), AND in-degree >= 1 in D!
#   What about x_c where c = col(u_{ij})? We need another u in W_{ij} to dominate x_c!
#   There are 3 colors outside {i,j}, say c1, c2, c3. We have u_{c1,c2} (col c3), u_{c1,c3} (col c2), u_{c2,c3} (col c1)...
#   Actually just use 15 vertices with u_0..u_4 AND y_0..y_4? No, let's check 20 vertices: v(0..4), x(5..9), u_{ij}(10..19)!
#   Wait: in D[W_{ij}], how many u_{ab}'s are in W_{ij}?
#   Make v_{m(a,b)} -> u_{ab} where m(a,b) is chosen in {0..4} \ {a, b, col(u_{ab})}.
#   Better: just check if u_{ij} alone (plus another u'_{ij} of a different color k' not in {i,j}) works!
#   Or even simpler: 5 vertices v[0..4], 5 vertices x[0..4], 10 vertices u[p] (two per color? No, 10 pairs -> 20 vertices total!).
pairs = [(i, j) for i in range(5) for j in range(i+1, 5)]
col20 = [i % 5 for i in range(10)]
arcs20 = []
for i in range(5):
    for a in range(5):
        if a != i:
            arcs20.append((5 + i, a)) # x_i -> v_a
for idx, (i, j) in enumerate(pairs):
    uid = 10 + idx
    others = [k for k in range(5) if k != i and k != j]
    c_u = others[0]
    in_v = others[1] # in_v not in {i, j, c_u}!
    col20.append(c_u)
    arcs20.append((in_v, uid)) # v_{in_v} -> u_{ij} (source-free!)
    for a in range(5):
        if a != c_u:
            arcs20.append((uid, 5 + a)) # u_{ij} -> x_a
# Wait: what about x_{c_u} in W_{ij}? It might not be dominated by u_{ij}!
# Let's check if ANY u_{ab} in W_{ij} dominates x_{c_u}!
# Let's just run check_digraph on 20v!
w20 = [Fraction(1, 5)]*5 + [Fraction(0)]*15
check_digraph("20v-5col-sf", 20, col20, arcs20, w20)
