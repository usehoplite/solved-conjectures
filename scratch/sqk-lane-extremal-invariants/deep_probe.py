import subprocess
import random
import itertools
from fractions import Fraction

SOLVER = "./scratch/sqk-lane-extremal-invariants/lqk_solver"
SHARP = "./scratch/sqk-lane-extremal-invariants/sharp_and_orient_sa"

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

def shift_graph(k):
    # Vertices: pairs (i, j) with 0 <= i < j < k; edge between (i, j) and (j, l)
    # Triangle-free (omega = 2), chi = ceil(log2(k))
    verts = [(i, j) for i in range(k) for j in range(i+1, k)]
    idx = {v: i for i, v in enumerate(verts)}
    edges = []
    for i in range(k):
        for j in range(i+1, k):
            for l in range(j+1, k):
                edges.append((idx[(i, j)], idx[(j, l)]))
    return len(verts), edges

def kneser(N, k):
    verts = list(itertools.combinations(range(N), k))
    edges = []
    for i in range(len(verts)):
        for j in range(i+1, len(verts)):
            if not (set(verts[i]) & set(verts[j])):
                edges.append((i, j))
    return len(verts), edges

def mycielski(n, edges):
    ne = list(edges)
    for u, v in edges:
        ne.append((u, n + v))
        ne.append((v, n + u))
    apex = 2 * n
    for i in range(n):
        ne.append((apex, n + i))
    return 2 * n + 1, ne

def orient_rand(edges, rng):
    return [(u, v) if rng.random() < 0.5 else (v, u) for u, v in edges]

def orient_with_digons(edges, rng, p_digon=0.2):
    arcs = []
    for u, v in edges:
        r = rng.random()
        if r < p_digon:
            arcs.append((u, v)); arcs.append((v, u))
        elif r < p_digon + (1 - p_digon)/2:
            arcs.append((u, v))
        else:
            arcs.append((v, u))
    return arcs

rng = random.Random(314159)
graphs = []

# 1. Shift graphs Sh_5 (n=10, omega=2), Sh_6 (n=15, omega=2), Sh_7 (n=21, omega=2, chi=3)
for k in [5, 6, 7]:
    n, e = shift_graph(k)
    for t in range(40):
        graphs.append((f"Shift_{k}_rand_{t}", n, orient_rand(e, rng)))

# 2. Kneser KG(7, 2) (n=21, omega=3, chi=5!)
n, e = kneser(7, 2)
for t in range(40):
    graphs.append((f"KG72_rand_{t}", n, orient_rand(e, rng)))

# 3. Mycielski(K3) (n=7, omega=3, chi=4) and Myc(Myc(K3)) (n=15, omega=3, chi=5!)
k3 = (3, [(0,1),(1,2),(0,2)])
mk3 = mycielski(*k3)
mmk3 = mycielski(*mk3)
for name, (n, e) in [("MycK3_7", mk3), ("MycMycK3_15", mmk3)]:
    for t in range(80):
        graphs.append((f"{name}_rand_{t}", n, orient_rand(e, rng)))
    for t in range(40):
        graphs.append((f"{name}_digon_{t}", n, orient_with_digons(e, rng, 0.2)))

# 4. Digon-allowed triangle-free graphs (Clebsch + R35 with digons)
clebsch = (16, [(x, y) for x in range(16) for y in range(x+1, 16) if (x^y).bit_count() in (1, 4)])
for t in range(40):
    graphs.append((f"Clebsch_digon_{t}", clebsch[0], orient_with_digons(clebsch[1], rng, 0.15)))

print(f"Probing {len(graphs)} graphs...")
results = solve_batch(graphs)
for fam in ["Shift_5", "Shift_6", "Shift_7", "KG72", "MycK3_7", "MycMycK3_15", "Clebsch_digon"]:
    sub = [r for r in results if r[1].startswith(fam)]
    sub.sort(key=lambda x: x[0])
    r = sub[0]
    val, name, n, m, nq, nmc, ok, f, mu, arcs = r
    supp = sum(1 for x in f if x > 1e-6)
    print(f"{fam:14s} (n={n:2d}): min val_LQK={val:.8f}  qk={nq:5d} supp(f)={supp:2d} |mu|={len(mu):2d}  ({name})")

# 5. Exact rational verification of Circ_16_[1,12,5,10] and Girth4Circ_14_[1,2,3,4] and Girth4Circ_17_[1,2,3,4,5]
def exact_verify_circulant(name, n, S):
    arcs = [(i, (i+s)%n) for i in range(n) for s in S]
    r = solve_batch([(name, n, arcs)])[0]
    val, _, _, _, nq, nmc, ok, f, mu, _ = r
    # For vertex-transitive digraphs, uniform f = 1/n is optimal!
    # Check exact max |N^+[Q]|/n over all QKs in mu and verify uniform f
    out_mask = [0]*n
    for u, v in arcs: out_mask[u] |= (1 << v)
    cov_sizes = []
    for Q, p in mu:
        cov = Q
        for v in range(n):
            if (Q >> v) & 1: cov |= out_mask[v]
        cov_sizes.append((Q.bit_count(), cov.bit_count(), p))
    # Exact rational check: if every Q in mu covers k vertices and mu is uniform over cyclic shifts, val = k/n
    k_max = max(c for _, c, _ in cov_sizes)
    print(f"\nEXACT CHECK {name}: LP val={val:.12f}, k_max/n = {k_max}/{n} = {float(Fraction(k_max, n)):.12f}, exact_match={abs(val - k_max/n) < 1e-10}")
    print(f"  sample QKs in mu*: {[(bin(Q).count('1'), c, round(p,4)) for (Q, p), (_, c, _) in zip(mu[:5], cov_sizes[:5])]}")
    # Print one QK explicitly
    Q0 = mu[0][0]
    qverts = [v for v in range(n) if (Q0 >> v) & 1]
    cov0 = Q0
    for v in qverts: cov0 |= out_mask[v]
    cverts = [v for v in range(n) if (cov0 >> v) & 1]
    print(f"  Q0={qverts}, N^+[Q0]={cverts} (size {len(cverts)}/{n})")

exact_verify_circulant("Circ_16_[1,12,5,10]", 16, [1, 12, 5, 10])
exact_verify_circulant("Girth4Circ_14_[1,2,3,4]", 14, [1, 2, 3, 4])
exact_verify_circulant("Girth4Circ_17_[1,2,3,4,5]", 17, [1, 2, 3, 4, 5])

# 6. Check WHY a source-free triangle-free graph can have val_sharp = 0.5!
# Wait: check C5 and C5 + 1 vertex!
C5_arcs = [(0,1),(1,2),(2,3),(3,4),(4,0)]
# What about a source-free triangle-free graph where some vertex v has NO in-neighbor in any QK? Impossible if QK covers v in <=2 steps?
# No! Wait: in C4: 0->1->2->3->0, QKs are {0,2}, {1,3}, val_sharp(C4) = 3/4.
# What about C4 + a sink 4 with 0->4, 2->4?
# No, if 0->4 and 2->4, then for Q={0,2}, 4 in N^+(Q) (score 1); for Q={1,3}, 4 not in N^+[Q], so Q={1,3,4} has 4 in Q (score 0.5)!
# WAIT A SECOND! Put f(4) = 1? No, for Q={0,2}, f(N^+(Q)) = 1!
# What if 0->4 (ONLY 0->4), and 4->... no, 4 is a sink!
# Let's test via sharp_and_orient_sa on R35_13 and print the exact source-free graph with val_sharp=0.5!
print("\nChecking val_sharp on small triangle-free source-free graphs...")
