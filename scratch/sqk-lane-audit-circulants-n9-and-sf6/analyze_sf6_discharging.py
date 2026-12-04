from fractions import Fraction

# Solve for exact discharging and tight configurations on odd oriented SF Delta^- <= 6 (e = 0)
# Recall:
# Sum_{v in V} (c(v) - d^+(v) - 2 - e - is_V1(v)) >= 0
# and Sum_{v in V} (d^+(v) - d^-(v)) = 0.
#
# Check the EXACT {1, 1/2}-discharging rule:
# Wait: if we use alpha = 0 (pure -d^+(v))? Let's test send_fn(k, p) = min(1, max(0, p - 4 - e)/k)
# vs send_fn(k, p) using exact LP or direct check!

def test_exact_transfer(Delta_in, e, alpha, send_fn):
    for k in range(1, Delta_in + 1):
        for p in range(1, Delta_in):
            assert send_fn(k, p) <= send_fn(k, p + 1)
    worst = Fraction(-1000)
    worst_states = []
    for d in range(1, Delta_in + 1):
        max_rec = max(send_fn(k, d) for k in range(1, Delta_in + 1))
        if max_rec > 1 - alpha:
            return Fraction(999), [("unbounded", d, max_rec)]
        for mu in range(1, Delta_in + 1):
            for is_V1 in (0, 1):
                d_min = 2 if (d in (1, 2) and is_V1 == 0) else 1
                val = mu - alpha * d - (1 - alpha) * d_min - 2 - e - is_V1 - d * send_fn(d, mu) + d_min * max_rec
                if val > worst:
                    worst = val
                    worst_states = [(d, mu, is_V1, d_min, max_rec, send_fn(d, mu), val)]
                elif val == worst:
                    worst_states.append((d, mu, is_V1, d_min, max_rec, send_fn(d, mu), val))
    return worst, worst_states

# Test for Delta^- = 6, e = 0:
# Wait: what if we use alpha = -1 (i.e. + d^-(v) - 2*d^+(v))?
# Then 1 - alpha = 2!
# Let's test send_fn(k, p) with alpha = -1, -1/2, 0, 1/2, 1!
for alpha in [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2)]:
    # For a given alpha, max allowed send_fn(k, p) is 1 - alpha.
    # Try setting send_fn(k, p) = 0 if p <= P0, else min(1-alpha, ...)
    for Delta_in, e in [(5, 0), (6, 1), (6, 0)]:
        # Optimal greedy send_fn(k, p) for a fixed alpha?
        # Better: solve by simple fixed-point / check!
        # For alpha = 0, Delta^-=5, e=0:
        #   send_fn(1, p) = 1 if p >= 5 else 0
        #   send_fn(2, p) = 1/2 if p >= 5 else 0
        #   send_fn(3, p) = 2/3 if p >= 5 else 0 ...
        def sf(k, p, a=alpha, e=e):
            if p <= 3 + e:
                return Fraction(0)
            # need p - a*k - (1-a)*d_min - 2 - e - is_V1 - k*t <= 0
            # worst is_V1: for k in (1,2), max of (d_min=1, V1=1) and (d_min=2, V1=0)
            if k in (1, 2):
                need = max(p - a*k - (1-a)*1 - 3 - e, p - a*k - (1-a)*2 - 2 - e)
            else:
                need = p - a*k - (1-a)*1 - 2 - e
            return max(Fraction(0), need / k)
        w, states = test_exact_transfer(Delta_in, e, alpha, sf)
        print(f"alpha={alpha}, Delta^-={Delta_in}, e={e}: worst={w}, tight={len(states)}")
        if w <= 0:
            for s in states[:10]:
                print("  tight:", s)
