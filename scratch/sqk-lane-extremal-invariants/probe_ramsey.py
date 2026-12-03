import subprocess
import random
import itertools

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

def undir_circulant(n, dists):
    edges = set()
    for i in range(n):
        for d in dists:
            u, v = i, (i + d) % n
            if u > v: u, v = v, u
            if u != v: edges.add((u, v))
    return n, sorted(edges)

def clebsch_graph():
    edges = []
    for x in range(16):
        for y in range(x + 1, 16):
            d = (x ^ y).bit_count()
            if d == 1 or d == 4:
                edges.append((x, y))
    return 16, edges

def paley17_undir():
    qr = set((x * x) % 17 for x in range(1, 17))
    return undir_circulant(17, qr)

def ramsey_3_4_8():
    return undir_circulant(8, [2, 3])

def ramsey_3_5_13():
    return undir_circulant(13, [1, 5])

def grotzsch_edges():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, (i + 1) % 5))
        edges.append((5 + i, (i + 4) % 5))
        edges.append((10, 5 + i))
    return 11, edges

def mycielski_edges(n, edges):
    new_edges = list(edges)
    for u, v in edges:
        new_edges.append((u, n + v))
        new_edges.append((v, n + u))
    apex = 2 * n
    for i in range(n):
        new_edges.append((apex, n + i))
    return 2 * n + 1, new_edges

def orient_random(edges, rng):
    return [(u, v) if rng.random() < 0.5 else (v, u) for u, v in edges]

def orient_balanced(n, edges, rng):
    arcs = orient_random(edges, rng)
    deg_diff = [0] * n
    for u, v in arcs:
        deg_diff[u] += 1
        deg_diff[v] -= 1
    for _ in range(500):
        improved = False
        for idx in range(len(arcs)):
            u, v = arcs[idx]
            cur = abs(deg_diff[u]) + abs(deg_diff[v])
            nxt = abs(deg_diff[u] - 2) + abs(deg_diff[v] + 2)
            if nxt < cur:
                arcs[idx] = (v, u)
                deg_diff[u] -= 2
                deg_diff[v] += 2
                improved = True
        if not improved:
            break
    return arcs

rng = random.Random(20261203)
graphs = []

n, edges = ramsey_3_4_8()
for t in range(300):
    graphs.append((f"R34_8_rand_{t}", n, orient_random(edges, rng)))
for t in range(200):
    graphs.append((f"R34_8_bal_{t}", n, orient_balanced(n, edges, rng)))
for S in [[2, 3], [2, 5], [6, 3], [6, 5]]:
    graphs.append((f"R34_8_circ_{S}", 8, [(i, (i+s)%8) for i in range(8) for s in S]))

n, edges = ramsey_3_5_13()
for t in range(150):
    graphs.append((f"R35_13_rand_{t}", n, orient_random(edges, rng)))
for t in range(150):
    graphs.append((f"R35_13_bal_{t}", n, orient_balanced(n, edges, rng)))
for S in [[1, 5], [1, 8]]:
    graphs.append((f"R35_13_circ_{S}", 13, [(i, (i+s)%13) for i in range(13) for s in S]))

n, edges = clebsch_graph()
for t in range(100):
    graphs.append((f"Clebsch_16_rand_{t}", n, orient_random(edges, rng)))
for t in range(100):
    graphs.append((f"Clebsch_16_bal_{t}", n, orient_balanced(n, edges, rng)))

n, edges = paley17_undir()
for signs in itertools.product([0, 1], repeat=4):
    pairs = [(1, 16), (2, 15), (4, 13), (8, 9)]
    S = [pairs[i][signs[i]] for i in range(4)]
    graphs.append((f"Paley17_circ_{S}", 17, [(i, (i+s)%17) for i in range(17) for s in S]))
for t in range(150):
    graphs.append((f"Paley17_rand_{t}", n, orient_random(edges, rng)))
for t in range(150):
    graphs.append((f"Paley17_bal_{t}", n, orient_balanced(n, edges, rng)))

gn, ge = grotzsch_edges()
mn, me = mycielski_edges(gn, ge)
for t in range(20):
    graphs.append((f"MycGrotz_23_rand_{t}", mn, orient_random(me, rng)))
for t in range(20):
    graphs.append((f"MycGrotz_23_bal_{t}", mn, orient_balanced(mn, me, rng)))

print(f"Solving {len(graphs)} Ramsey/high-chi orientations...")
results = solve_batch(graphs)
results.sort(key=lambda x: x[0])
bad = [r for r in results if not r[6]]
print(f"LP failures: {len(bad)}")

for fam in ["R34_8", "R35_13", "Clebsch_16", "Paley17", "MycGrotz_23"]:
    sub = [r for r in results if r[1].startswith(fam)]
    sub.sort(key=lambda x: x[0])
    r = sub[0]
    val, name, n, m, nq, nmc, ok, f, mu, arcs = r
    supp = sum(1 for x in f if x > 1e-6)
    print(f"{fam:12s} (n={n:2d}, m={m:2d}): min val={val:.8f}  qk={nq:5d} supp(f)={supp:2d} |mu|={len(mu):2d}  ({name})")
    if len(sub) > 1:
        vals = sorted(set(round(x[0], 6) for x in sub))[:5]
        print(f"   lowest distinct vals: {vals}")
