import subprocess
import random
import itertools
from fractions import Fraction

SOLVER = "./scratch/sqk-lane-extremal-invariants/lqk_solver"

def solve_batch(graphs):
    inp_lines = []
    for name, n, arcs in graphs:
        flat = " ".join(f"{u} {v}" for u, v in arcs)
        inp_lines.append(f"{n} {len(arcs)} {flat}")
    proc = subprocess.run(
        [SOLVER, "--stdin"],
        input="\n".join(inp_lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    results = []
    for (name, n, arcs), line in zip(graphs, proc.stdout.strip().splitlines()):
        left, right = line.split(" | ")
        parts = left.split()
        val = float(parts[0])
        obj = float(parts[1])
        nq = int(parts[2])
        nmc = int(parts[3])
        ok = int(parts[4])
        f = [float(x) for x in parts[5:]]
        rparts = right.split()
        mu_sz = int(rparts[0])
        mu = [(int(rparts[1 + 2*i]), float(rparts[2 + 2*i])) for i in range(mu_sz)]
        results.append((val, name, n, len(arcs), nq, nmc, ok, f, mu, arcs))
    return results

def circulant(n, S):
    return [(i, (i + s) % n) for i in range(n) for s in S]

def has_dir_c3(n, arcs):
    adj = [set() for _ in range(n)]
    for u, v in arcs: adj[u].add(v)
    for u in range(n):
        for v in adj[u]:
            for w in adj[v]:
                if u in adj[w]:
                    return True
    return False

def has_undir_k3(n, arcs):
    adj = [set() for _ in range(n)]
    for u, v in arcs:
        adj[u].add(v); adj[v].add(u)
    for u in range(n):
        for v in adj[u]:
            if v > u and (adj[u] & adj[v]):
                return True
    return False

def clique_num(n, arcs):
    adj = [0]*n
    for u, v in arcs:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    best = 0
    def bk(R, P):
        nonlocal best
        if P == 0:
            best = max(best, R.bit_count())
            return
        if R.bit_count() + P.bit_count() <= best:
            return
        while P:
            v = (P & -P).bit_length() - 1
            bk(R | (1 << v), P & adj[v])
            P &= ~(1 << v)
    bk(0, (1 << n) - 1)
    return best

def lex_product(n1, arcs1, n2, arcs2):
    arcs = []
    for u, v in arcs1:
        for a in range(n2):
            for b in range(n2):
                arcs.append((u * n2 + a, v * n2 + b))
    for i in range(n1):
        for a, b in arcs2:
            arcs.append((i * n2 + a, i * n2 + b))
    return n1 * n2, arcs

graphs = []

# 1. Inspect Circ_16_[1, 12, 5, 10] and all circulants with NO directed C3 (girth >= 4) up to n=21
for n in range(5, 22):
    half = list(range(1, (n + 1) // 2))
    # For n <= 15 enumerate ALL oriented circulant connection sets of size >= 2 with no dir C3
    # For n > 15 sample
    rng = random.Random(1000 + n)
    cand_S = []
    if n <= 13:
        for mask in range(1, 1 << len(half)):
            if mask.bit_count() < 2 or mask.bit_count() > 5: continue
            base = [half[i] for i in range(len(half)) if (mask >> i) & 1]
            for signs in itertools.product([1, -1], repeat=len(base)):
                S = [(b * sg) % n for b, sg in zip(base, signs)]
                Sset = set(S)
                if any((n - x) % n in Sset for x in Sset): continue
                # Check directed C3: exists a,b,c in S with a+b+c = 0 mod n
                c3 = any(((a + b + c) % n == 0) for a in S for b in S for c in S)
                if not c3:
                    cand_S.append(tuple(sorted(S)))
    else:
        for _ in range(800):
            k = rng.randint(2, min(5, len(half)))
            base = rng.sample(half, k)
            S = [(b * rng.choice([1, -1])) % n for b in base]
            Sset = set(S)
            if any((n - x) % n in Sset for x in Sset): continue
            c3 = any(((a + b + c) % n == 0) for a in S for b in S for c in S)
            if not c3:
                cand_S.append(tuple(sorted(S)))
    cand_S = sorted(set(cand_S))
    if len(cand_S) > 60:
        cand_S = rng.sample(cand_S, 60)
    for S in cand_S:
        graphs.append((f"Girth4Circ_{n}_{list(S)}", n, circulant(n, S)))

# 2. Undirected triangle-free circulants (no a+b=c mod n in S U (-S))
for n in range(5, 24):
    half = list(range(1, (n + 1) // 2))
    rng = random.Random(2000 + n)
    cand_S = []
    for _ in range(800):
        k = rng.randint(2, min(5, len(half)))
        base = rng.sample(half, k)
        S = [(b * rng.choice([1, -1])) % n for b in base]
        U = set(S) | set((n - x) % n for x in S)
        if any((a + b) % n in U for a in U for b in U):
            continue
        cand_S.append(tuple(sorted(S)))
    for S in sorted(set(cand_S))[:40]:
        graphs.append((f"TriFreeCirc_{n}_{list(S)}", n, circulant(n, S)))

# 3. C5[C5] (n=25, girth 4? No, undirected triangles? Wait: C5[C5] has C5 blowup, omega=2*2=4? No, C5 has omega=2 so C5[C5] has omega=4, directed girth = 4? No, C5[C5] has no directed C3!)
C5 = (5, [(0,1),(1,2),(2,3),(3,4),(4,0)])
n_c5c5, a_c5c5 = lex_product(5, C5[1], 5, C5[1])
graphs.append(("Lex_C5[C5]", n_c5c5, a_c5c5))

# Also C7[C3] (n=21), C5[C7]? (n=35 too big? wait C5[C3] is n=15)
C7 = (7, [(i, (i+1)%7) for i in range(7)])
C3 = (3, [(0,1),(1,2),(2,0)])
graphs.append(("Lex_C5[C3]", *lex_product(5, C5[1], 3, C3[1])))
graphs.append(("Lex_C7[C3]", *lex_product(7, C7[1], 3, C3[1])))

# 4. Also check Circ_16_[1, 12, 5, 10] and all 4-regular / 5-regular circulants on n=10..18 with omega <= 3
graphs.append(("Circ_16_[1,12,5,10]", 16, circulant(16, [1, 12, 5, 10])))

# 5. Direct product / Cartesian product of C3 x C3, C3 x C5, C5 x C5, T5 x C3
def cart_product(n1, a1, n2, a2):
    arcs = []
    for u, v in a1:
        for b in range(n2):
            arcs.append((u*n2+b, v*n2+b))
    for a in range(n1):
        for u, v in a2:
            arcs.append((a*n2+u, a*n2+v))
    return n1*n2, arcs

def tensor_product(n1, a1, n2, a2):
    arcs = []
    for u1, v1 in a1:
        for u2, v2 in a2:
            arcs.append((u1*n2+u2, v1*n2+v2))
    return n1*n2, arcs

T5 = (5, circulant(5, [1, 2]))
graphs.append(("Cart_C3xC3", *cart_product(3, C3[1], 3, C3[1])))
graphs.append(("Cart_C3xC5", *cart_product(3, C3[1], 5, C5[1])))
graphs.append(("Cart_C5xC5", *cart_product(5, C5[1], 5, C5[1])))
graphs.append(("Cart_T5xC3", *cart_product(5, T5[1], 3, C3[1])))
graphs.append(("Tensor_C3xC5", *tensor_product(3, C3[1], 5, C5[1])))
graphs.append(("Tensor_T5xC3", *tensor_product(5, T5[1], 3, C3[1])))
graphs.append(("Tensor_T5xC5", *tensor_product(5, T5[1], 5, C5[1])))

print(f"Solving {len(graphs)} non-tournament digraphs...")
results = solve_batch(graphs)
results.sort(key=lambda x: x[0])
bad = [r for r in results if not r[6]]
print(f"LP failures: {len(bad)}")

print("\n=== TOP 25 LOWEST OVERALL ===")
for r in results[:25]:
    val, name, n, m, nq, nmc, ok, f, mu, arcs = r
    om = clique_num(n, arcs) if n <= 21 else -1
    c3 = has_dir_c3(n, arcs)
    k3 = has_undir_k3(n, arcs)
    supp = sum(1 for x in f if x > 1e-6)
    print(f"val={val:.8f}  n={n:2d} m={m:3d} omega={om:2d} dirC3={int(c3)} undirK3={int(k3)} qk={nq:5d} |mu|={len(mu):2d}  {name}")

print("\n=== TOP 15 LOWEST WITH NO DIRECTED C3 (girth >= 4) ===")
g4 = [r for r in results if not has_dir_c3(r[2], r[9])]
for r in g4[:15]:
    val, name, n, m, nq, nmc, ok, f, mu, arcs = r
    om = clique_num(n, arcs) if n <= 21 else -1
    k3 = has_undir_k3(n, arcs)
    print(f"val={val:.8f}  n={n:2d} m={m:3d} omega={om:2d} undirK3={int(k3)} qk={nq:5d} |mu|={len(mu):2d}  {name}")

print("\n=== TOP 15 LOWEST UNDIRECTED TRIANGLE-FREE (omega <= 2) ===")
tf = [r for r in results if not has_undir_k3(r[2], r[9])]
for r in tf[:15]:
    val, name, n, m, nq, nmc, ok, f, mu, arcs = r
    print(f"val={val:.8f}  n={n:2d} m={m:3d} qk={nq:5d} |mu|={len(mu):2d}  {name}")
