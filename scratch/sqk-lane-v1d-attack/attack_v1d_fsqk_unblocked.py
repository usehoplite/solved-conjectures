from fractions import Fraction
import random
from probe_v1d_fsqk import all_qks, exact_v1d_fsqk, is_local_in_king, is_unblocked, is_lik_covered, is_source_free

# Test targeted adversarial constructions for V1D-FSQK on unblocked & lik-covered digraphs:
# Idea: Make t have UNIQUE in-neighbor u_t (which is a local-in-king, e.g. in a C3 or tournament),
# and try to make u_t have high in-degree from an IS I or make all V1D-QKs for t overlap heavily!

rng = random.Random(12345)

def check_graph(name, n, out, check_t=None):
    unb = is_unblocked(n, out)
    lik = is_lik_covered(n, out)
    ts = range(n) if check_t is None else [check_t]
    best = Fraction(0)
    best_t = -1
    for t in ts:
        v = exact_v1d_fsqk(n, out, t)
        if v is not None and v > best:
            best = v
            best_t = t
    if best > Fraction(1, 2):
        print(f"!!! CE FOUND {name}: n={n}, unb={unb}, lik={lik}, t={best_t}, val={best}, out={out}")
        return True
    return False

# 1. Local-in-king-covered where t is a SINK (blocked!) with unique in-neighbor u_t in C3 or K2*!
# Wait: suppose u_t = 0 is in C3 (0->1->2->0), and 0 -> t (t=3 is a sink!).
# Every vertex has a local-in-king in-neighbor: 0<-2, 1<-0, 2<-1, 3<-0!
# What is V1D-FSQK at t=3?
# QKs of D: {0}, {1, 3}, {2, 3}.
# V1D-QKs for t=3: {0} (since 0->3), {1, 3} (since 3 in Q), {2, 3} (since 3 in Q)!
# Distribution: 1/2 {0} + 1/4 {1,3} + 1/4 {2,3} => marginals (1/2, 1/4, 1/4, 1/2) <= 1/2!
# Now what if we attach a gadget to 1 and 2 so {1, 3} and {2, 3} are NOT QKs or overlap on some vertex?!
print("Testing structured lik-covered & unblocked gadgets...")
# Gadget A: C3 (0->1->2->0), 0->3 (sink t=3), plus 1->4, 2->4 (sink 4)
# QKs: {0, 4} (wait: 0->1->4 so 4 is 2-reached by 0! So {0} is STILL a QK!), {1, 3}, {2, 3}
# What if we add 4->5 with 0->4?
# Let's do SA in Python on small n=5,6,7,8 specifically maximizing exact_v1d_fsqk(D, 0) subject to lik_covered (and subject to unblocked)!

for mode in ["lik_covered", "unblocked"]:
    for n in [5, 6, 7]:
        best_val = Fraction(0)
        best_out = None
        for restart in range(25):
            # Seed with a tournament or C3-based unblocked/lik-covered digraph
            out = [0] * n
            # Start with a C3 on 0,1,2 and make rest unblocked
            for i in range(n):
                out[i] |= (1 << ((i + 1) % n))
                if n >= 4:
                    out[i] |= (1 << ((i + 2) % n))
            if mode == "lik_covered" and restart % 2 == 0:
                # Make 0 a sink fed by 1, and 1..n-1 a tournament/C3
                out = [0] * n
                for u in range(1, n):
                    for v in range(u + 1, n):
                        if rng.random() < 0.5: out[u] |= (1 << v)
                        else: out[v] |= (1 << u)
                # Ensure 1..n-1 is source-free & unblocked (e.g. regular tournament or add arcs)
                for u in range(1, n):
                    out[u] |= (1 << (1 + (u % (n - 1))))
                out[1] |= (1 << 0)
            if not is_source_free(n, out): continue
            if mode == "unblocked" and not is_unblocked(n, out): continue
            if mode == "lik_covered" and not is_lik_covered(n, out): continue

            cur_val = exact_v1d_fsqk(n, out, 0)
            if cur_val > best_val:
                best_val = cur_val
                best_out = list(out)
            if cur_val > Fraction(1, 2):
                print(f"!!! CE ({mode}, n={n}): val={cur_val}, out={out}")
                break

            for step in range(120):
                u = rng.randrange(n)
                v = rng.randrange(n)
                if u == v: continue
                out[u] ^= (1 << v)
                ok = is_source_free(n, out) and (is_unblocked(n, out) if mode == "unblocked" else is_lik_covered(n, out))
                if not ok:
                    out[u] ^= (1 << v)
                    continue
                nv = exact_v1d_fsqk(n, out, 0)
                if nv is None:
                    out[u] ^= (1 << v)
                    continue
                if nv >= cur_val or rng.random() < 0.15:
                    cur_val = nv
                    if cur_val > best_val:
                        best_val = cur_val
                        best_out = list(out)
                    if cur_val > Fraction(1, 2):
                        print(f"!!! CE ({mode}, n={n}): val={cur_val}, out={out}")
                        break
                else:
                    out[u] ^= (1 << v)
            if best_val > Fraction(1, 2):
                break
        print(f"SA {mode:11s} n={n}: max val_V1D_FSQK = {best_val} (float={float(best_val):.4f}), sample={best_out}")
