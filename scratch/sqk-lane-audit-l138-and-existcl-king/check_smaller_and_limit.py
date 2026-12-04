from fractions import Fraction
import math

# Check exact feasibility of (nx, ny) for all nx, ny <= 11 using exact rational LP / algebra!
# For odd nx=2mx+1, ny=2my+1, we have variables a>0, c>0, g0>0 and integer 0<=kx<=ny, ky = ceil(nx - nx*kx/ny)
# Conditions (all strict < W/2 where W = g0 + nx*a + ny*c):
# (1) 2*(g0 + (mx+1)*a) < W   <=>  g0 + a < ny*c
# (2) 2*((mx+1)*a + kx*c) < W <=>  a + (2*kx - ny)*c < g0
# (3) 2*((my+1)*c + g0 + ky*a) < W <=> g0 + (2*ky - nx)*a + c < 0  => (nx - 2*ky)*a > g0 + c
# Note: (1) & (2) need a + (2*kx - ny)*c < ny*c - a  <=>  a < (ny - kx)*c
# Note: (3) & (2) need (nx - 2*ky)*a > a + (2*kx - ny + 1)*c  <=>  (nx - 2*ky - 1)*a > (2*kx - ny + 1)*c
# Wait: with fractional kx (which we get via uneven out-degrees in K_{nx, ny}, i.e., sum of out-degrees = E),
# we can have kx_avg = E/nx and ky_avg = (nx*ny - E)/ny, so 2*kx - ny = 2E/nx - ny, etc.
# For regular degrees, check all (nx, ny) with 1 + 2*nx + ny < 28:
for nx in range(3, 12, 2):
    mx = (nx - 1) // 2
    for ny in range(3, 12, 2):
        my = (ny - 1) // 2
        n = 1 + 2 * nx + ny
        # Check if there exist a, c, g0 > 0 and integer E (0 <= E <= nx*ny) with
        # max_x_out = ceil(E/nx), max_y_out = ceil((nx*ny - E)/ny)
        for E in range(0, nx * ny + 1):
            kx = (E + nx - 1) // nx
            ky = (nx * ny - E + ny - 1) // ny
            # Conditions:
            # a < (ny - kx) * c   [from (1)+(2)]
            # (nx - 2*ky - 1) * a > (2*kx - ny + 1) * c  [from (3)+(2)]
            # Also g0 > 0 and (1): a < ny*c, and (3): (nx - 2*ky)*a > c
            lhs_coeff = nx - 2 * ky - 1
            rhs_coeff = 2 * kx - ny + 1
            if ny - kx <= 0 or lhs_coeff <= 0:
                continue
            # Need rhs_coeff / lhs_coeff < a/c < ny - kx
            if rhs_coeff < lhs_coeff * (ny - kx):
                # Feasible!
                if n <= 28:
                    print(f"FEASIBLE at n={n}: nx={nx}, ny={ny}, E={E}, kx={kx}, ky={ky}, a/c in ({rhs_coeff}/{lhs_coeff}, {ny-kx})")
                    break

# Also compute exact Exist-CL ratio for balanced large family (nx = ny = 2m+1)
# Optimal continuous parameters: g0 = 2/sqrt(3) - 1, C = 2*g0*(1-g0)/(1+g0), A = 1 - g0 - C, alpha = (r - A/2)/C
t = 2.0 / math.sqrt(3.0) - 1.0
C_opt = 2.0 * t * (1.0 - t) / (1.0 + t)
A_opt = 1.0 - t - C_opt
r_opt = 2.0 * math.sqrt(3.0) - 3.0
alpha_opt = (r_opt - A_opt / 2.0) / C_opt
print(f"\nAsymptotic optimum: g0={t:.6f}, A={A_opt:.6f}, C={C_opt:.6f}, alpha={alpha_opt:.6f}, r=2*sqrt(3)-3={r_opt:.6f}")

for m in [10, 20, 50]:
    nx = ny = 2 * m + 1
    # scale so a, c, g0 are integers
    S = 10000
    a = round(S * A_opt / nx)
    c = round(S * C_opt / ny)
    g0 = round(S * t)
    kx = round(alpha_opt * ny)
    ky = nx - kx
    W = g0 + nx * a + ny * c
    rX = Fraction((m + 1) * a + kx * c, W)
    rY0 = Fraction(g0 + (m + 1) * c + ky * a, W)
    rY1 = Fraction(g0 + (m + 1) * a, W)
    rG = Fraction(g0 + nx * a, W)
    r_max = max(rX, rY0, rY1)
    print(f"m={m} (n={1+3*nx}): rG={float(rG):.5f}, rX={float(rX):.5f}, rY0={float(rY0):.5f}, rY1={float(rY1):.5f} -> Exist-CL={r_max} ({float(r_max):.6f})")
