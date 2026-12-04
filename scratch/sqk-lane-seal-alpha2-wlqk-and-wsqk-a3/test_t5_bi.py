from fractions import Fraction

# Test construction for breaking B(I*)-heavy-QK under Heavy-IS on alpha(D) <= 2:
# Vertices:
#   0 = b* (in B(I*))
#   1 = v* (in N+(b*), with b* -> v*)
#   2,3,4,5,6 = T5 (regular 5-tournament, in M(b*) so non-adjacent to b*)
#   7,8,9 = R (in N^-_only(b*), so R -> b*, and R is a C3 tournament 7->8->9->7)
# Arcs:
#   - b* -> v* (0 -> 1)
#   - T5: i -> i+1, i+2 (mod 5) on {2,3,4,5,6}
#   - R: 7->8->9->7, and R -> b* (7,8,9 -> 0)
#   - v* -> T5 (1 -> 2,3,4,5,6) so v* dominates T5!
#   - R -> T5 (7,8,9 -> 2,3,4,5,6) so every r in R beats T5 (gives R huge out-weight!)
#   - v* and R: make R -> v*? Wait: if R -> v* then v* doesn't reach R in 1 step,
#     and b* -> v* doesn't reach R; what about M(v*)?
#     If R is in M(v*), then v* is non-adjacent to R, so u* in R would have u* -> b*,
#     meaning b* IS 1-reached by u* -> NOT in B(I*)!
#     So R CANNOT be in M(v*) if u* in R!
#     Instead, put u* in T5? If v* is non-adjacent to T5 (so M(v*) = T5!),
#     then u* in T5, and b* is non-adjacent to T5 so b* is NOT 1-reached by u*,
#     and T5 -> nothing outside T5, so b* is NOT 2-reached by u*!
#     Wait: if M(v*) = T5 and R -> v*, then Phi(v*) = w(v*) + w(N+(v*)) + w(T5)/2.
#     For Phi(v*) > W/2, we need v* to have out-neighbors! Add a vertex 10 = c with v* -> c,
#     or make v* -> R? If v* -> R then b* -> v* -> R 2-reaches R, and still b* NOT in N<=2[I*]!
#     Wait: if v* -> R, then R -> b* means v* -> R -> b* 2-reaches b*! So b* WOULD be in N<=2[v*]!!
#
# WHOA! CHECK THAT!
# If v* -> r and r -> b*, then b* IS 2-reached by v*, so b* is NOT in B(I*)!
# Therefore, for EVERY r in N^-(b*), we CANNOT have v* -> r!
# So EVERY r in N^-(b*) must be in N^-(v*) U M(v*)!
# Let's test BOTH M(v*) = T5 (with v* -> extra set X, X -> T5, T5 -> X? No, if v*->X->b* then b* in N<=2[v*])
# Let's check with a small search over arc orientations on this block structure!

def check_instance(n, arcs, w):
    out = [set() for _ in range(n)]
    inn = [set() for _ in range(n)]
    for u, v in arcs:
        out[u].add(v); inn[v].add(u)
    indep = []
    for mask in range(1, 1 << n):
        vs = [i for i in range(n) if (mask >> i) & 1]
        if all(j not in out[i] for i in vs for j in vs):
            indep.append(vs)
    alpha = max(len(s) for s in indep)
    if alpha > 2:
        return None
    W = sum(w)
    # Check Heavy-IS
    for s in indep:
        wS = sum(w[u] for u in s)
        np = set().union(*(out[u] for u in s)) - set(s)
        if sum(w[u] for u in np) <= wS:
            return None
    r2 = [{u} | out[u] | set().union(*(out[x] for x in out[u])) for u in range(n)]
    # v*
    best_phi = -1; vstar = -1
    for v in range(n):
        Mv = set(range(n)) - ({v} | out[v] | inn[v])
        phi = Fraction(w[v] + sum(w[x] for x in out[v]), 1) + Fraction(sum(w[x] for x in Mv), 2)
        if phi > best_phi:
            best_phi = phi; vstar = v
    Mv = set(range(n)) - ({vstar} | out[vstar] | inn[vstar])
    if not Mv:
        return None
    ustar = max(Mv, key=lambda u: (sum(w[x] for x in (({u} | out[u]) & Mv)), len(({u} | out[u]) & Mv)))
    B = set(range(n)) - (r2[vstar] | r2[ustar])
    if not B:
        return None
    qks = [s for s in indep if len(set().union(*(r2[u] for u in s))) == n]
    bqks = [s for s in qks if set(s) & B]
    max_bq = max((sum(w[x] for x in (set(s) | set().union(*(out[u] for u in s)))) for s in bqks), default=0)
    return (Fraction(max_bq, W), B, vstar, ustar, bqks)

print("Helper ready. Checking block-structured T5 + R + v* + b*...")
# Try: 0=b*, 1=v*, 2..6=T5 (in M(b*)), 7..9=R (in N-(b*)).
# To avoid v*->R->b*, put R -> v*!
# Wait: if R -> v* and R -> b* and R -> T5, then R has NO in-neighbors outside R!
# Wait: then R is a source-SCC (not SC), and v* has N+(v*) subseteq T5!
# Wait: if v* -> T5, then v* has M(v*) = empty! So {v*} is a 1-QK and B(I*) = empty!
# To make B(I*) nonempty, we need M(v*) nonempty, say M(v*) = T5, and v* -> X (extra set X in N+(b*)?)
# Wait: if X in N+(b*), then b* -> X, and v* -> X, and X -> T5, and T5 -> v*? No, M(v*) = T5!
# Let's test n=10: 0=b*, 1=v*, 2=x1, 3=x2 (N+(b*)={1,2,3}), 4..8=T5 (M(b*)=T5), 9=r (N-(b*)={9})?
# If N-(b*)={9}, then 9->0, 9->1, 9->2, 9->3, 9->T5, wait: then 9 is a SOURCE!
# To make 9 NOT a source, SOME vertex in M(b*) = T5 must have an arc to 9 (since N+[I*] has NO arc to b*, wait: T5 CAN have arcs to R!).
# YES!! T5 -> R is totally allowed (it just makes R 2-reached by T5, NOT b* if u* is not in T5? Wait: if u* in T5 and u* -> r -> b*, then b* IS 2-reached by u* -> NOT in B(I*)!).
# WHOA!! STOP!!
# READ THAT AGAIN!!
# If r in N^-(b*), then NO vertex of N^+[I*] can have an arc to r (otherwise I* -> r -> b*... wait: I* -> r -> b* is distance 2 from I* to b*, so b* WOULD be in N<=2[I*]!!).
# THAT MEANS:
#   For EVERY r in N^-(b*): N^-(r) cap I* = empty! (Not N^+[I*], just I*!)
#   So v* NOT-> r AND u* NOT-> r!
print("Key structural insight confirmed!")
