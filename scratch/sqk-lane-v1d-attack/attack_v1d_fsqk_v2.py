from fractions import Fraction
import random
from probe_v1d_fsqk import exact_v1d_fsqk, is_unblocked, is_lik_covered, is_source_free

rng = random.Random(2026)

for mode in ["unblocked", "lik_covered"]:
    for n in [5, 6, 7, 8]:
        best_val = Fraction(0)
        best_out = None
        evals = 0
        for restart in range(20):
            # Seed with complete digraph (100% unblocked!) and randomly thin arcs while keeping mode
            out = [((1 << n) - 1) ^ (1 << u) for u in range(n)]
            if mode == "lik_covered" and restart % 2 == 0:
                # Make 0 a sink! Still lik_covered since 1..n-1 is complete!
                out[0] = 0
            # Thin randomly to sparse
            arcs = [(u, v) for u in range(n) for v in range(n) if u != v and ((out[u] >> v) & 1)]
            rng.shuffle(arcs)
            for (u, v) in arcs:
                out[u] ^= (1 << v)
                ok = is_source_free(n, out) and (is_unblocked(n, out) if mode == "unblocked" else is_lik_covered(n, out))
                if not ok:
                    out[u] ^= (1 << v)
            cur_val = exact_v1d_fsqk(n, out, 0)
            evals += 1
            if cur_val > best_val:
                best_val = cur_val
                best_out = list(out)
            if cur_val > Fraction(1, 2):
                print(f"!!! CE ({mode}, n={n}): val={cur_val}, out={out}")
                break
            steps = 80 if n <= 7 else 40
            for _ in range(steps):
                u = rng.randrange(n)
                v = rng.randrange(n)
                if u == v: continue
                out[u] ^= (1 << v)
                ok = is_source_free(n, out) and (is_unblocked(n, out) if mode == "unblocked" else is_lik_covered(n, out))
                if not ok:
                    out[u] ^= (1 << v)
                    continue
                nv = exact_v1d_fsqk(n, out, 0)
                evals += 1
                if nv >= cur_val or rng.random() < 0.2:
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
        print(f"SA {mode:11s} n={n} ({evals} evals): max val_V1D_FSQK = {best_val} ({float(best_val):.4f})")
