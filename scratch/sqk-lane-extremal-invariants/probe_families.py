import subprocess
import random
import itertools
from fractions import Fraction

SOLVER = "./scratch/sqk-lane-extremal-invariants/lqk_solver"

def solve_batch(graphs):
    """graphs: list of (name, n, arcs)"""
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
        results.append((val, name, n, len(arcs), nq, nmc, ok, f, mu))
    return results

def circulant(n, S):
    arcs = []
    for i in range(n):
        for s in S:
            arcs.append((i, (i + s) % n))
    return arcs

def paley_tournament(p):
    # p = 3 mod 4 prime
    qr = set((x * x) % p for x in range(1, p))
    return circulant(p, sorted(qr))

def lex_product(n1, arcs1, n2, arcs2):
    # D1[D2]
    arcs = []
    for u, v in arcs1:
        for a in range(n2):
            for b in range(n2):
                arcs.append((u * n2 + a, v * n2 + b))
    for i in range(n1):
        for a, b in arcs2:
            arcs.append((i * n2 + a, i * n2 + b))
    return n1 * n2, arcs

def petersen_edges():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    return 10, edges

def grotzsch_edges():
    # Mycielskian of C5: 0..4 = C5, 5..9 = shadows, 10 = apex
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, (i + 1) % 5))
        edges.append((5 + i, (i + 4) % 5))
        edges.append((10, 5 + i))
    return 11, edges

def chvatal_edges():
    # 12-vertex 4-regular triangle-free 4-chromatic graph
    adj = [
        (0,1),(0,4),(0,6),(0,9),
        (1,2),(1,5),(1,7),
        (2,3),(2,6),(2,8),
        (3,4),(3,7),(3,9),
        (4,5),(4,8),
        (5,10),(5,11),
        (6,10),(6,11),
        (7,8),(7,11),
        (8,10),
        (9,10),(9,11)
    ]
    return 12, adj

def mycielski_edges(n, edges):
    new_edges = list(edges)
    for u, v in edges:
        new_edges.append((u, n + v))
        new_edges.append((v, n + u))
    apex = 2 * n
    for i in range(n):
        new_edges.append((apex, n + i))
    return 2 * n + 1, new_edges

def orient_random(n, edges, rng):
    arcs = []
    for u, v in edges:
        if rng.random() < 0.5:
            arcs.append((u, v))
        else:
            arcs.append((v, u))
    return arcs

def has_in_domination(n, arcs):
    in_nb = [set() for _ in range(n)]
    for u, v in arcs:
        in_nb[v].add(u)
    for w in range(n):
        w_cl = in_nb[w] | {w}
        for v in range(n):
            if v != w and w_cl.issubset(in_nb[v]):
                return True
    return False

graphs = []

# 1. Paley tournaments
for p in [3, 7, 11, 19, 23]:
    graphs.append((f"Paley_{p}", p, paley_tournament(p)))

# 2. Circulants (oriented, no digons)
for n in [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]:
    # Try cyclic tournaments (odd n)
    if n % 2 == 1:
        S = list(range(1, (n + 1) // 2))
        graphs.append((f"CyclicT_{n}", n, circulant(n, S)))
    # Try sparse oriented circulants of degree 2, 3, 4
    half = list(range(1, (n + 1) // 2))
    rng = random.Random(42 + n)
    for deg in [2, 3, 4]:
        if deg > len(half): continue
        combos = list(itertools.combinations(half, deg))
        if len(combos) > 40:
            combos = rng.sample(combos, 40)
        for comb in combos:
            # pick signs
            for signs in [tuple(1 for _ in comb), tuple((-1)**i for i in range(deg))]:
                S = [(s * sg) % n for s, sg in zip(comb, signs)]
                if any((n - x) % n in S for x in S): continue
                graphs.append((f"Circ_{n}_{S}", n, circulant(n, S)))

# 3. Blow-ups / Lexicographic products
C3 = (3, [(0,1),(1,2),(2,0)])
C5 = (5, [(0,1),(1,2),(2,3),(3,4),(4,0)])
T5 = (5, circulant(5, [1, 2]))
T7 = (7, paley_tournament(7))
E2 = (2, [])
E3 = (3, [])
P2 = (2, [(0,1)])
P3 = (3, [(0,1),(1,2)])
K2 = (2, [(0,1),(1,0)])

for name1, (n1, a1) in [("C3", C3), ("C5", C5), ("T5", T5), ("T7", T7)]:
    for name2, (n2, a2) in [("E2", E2), ("E3", E3), ("P2", P2), ("P3", P3), ("K2", K2), ("C3", C3)]:
        if n1 * n2 <= 21:
            n, arcs = lex_product(n1, a1, n2, a2)
            graphs.append((f"Lex_{name1}[{name2}]", n, arcs))

# 4. High-girth & high-chi orientations (Petersen, Grotzsch, Chvatal, M(K4) n=9 chi=4, M(C5)=Grotzsch)
rng = random.Random(12345)
for fam_name, (n, edges) in [
    ("Petersen", petersen_edges()),
    ("Grotzsch", grotzsch_edges()),
    ("Chvatal", chvatal_edges()),
    ("Myc_K4", mycielski_edges(4, [(i,j) for i in range(4) for j in range(i+1,4)])),
]:
    for trial in range(100):
        arcs = orient_random(n, edges, rng)
        graphs.append((f"{fam_name}_{trial}", n, arcs))

# 5. Random oriented graphs with delta^- >= 1, delta^+ >= 2, no in-domination (n=8..14)
for n in [8, 9, 10, 11, 12, 13, 14]:
    cnt = 0
    attempts = 0
    while cnt < 50 and attempts < 5000:
        attempts += 1
        p = rng.uniform(0.35, 0.85)
        arcs = []
        indeg = [0]*n
        outdeg = [0]*n
        for u in range(n):
            for v in range(u+1, n):
                if rng.random() < p:
                    if rng.random() < 0.5:
                        arcs.append((u, v)); outdeg[u]+=1; indeg[v]+=1
                    else:
                        arcs.append((v, u)); outdeg[v]+=1; indeg[u]+=1
        if min(indeg) >= 1 and min(outdeg) >= 2 and not has_in_domination(n, arcs):
            graphs.append((f"MinCand_{n}_{cnt}", n, arcs))
            cnt += 1

print(f"Probing {len(graphs)} digraphs...")
results = solve_batch(graphs)
results.sort(key=lambda x: x[0])

bad = [r for r in results if not r[6]]
print(f"LP failures: {len(bad)}")
print("\n=== TOP 35 LOWEST val_LQK(D) OVERALL ===")
for r in results[:35]:
    val, name, n, m, nq, nmc, ok, f, mu = r
    supp = sum(1 for x in f if x > 1e-6)
    print(f"val={val:.8f}  n={n:2d} m={m:3d} qk={nq:5d} supp(f)={supp:2d} |mu|={len(mu):2d}  {name}")

print("\n=== LOWEST BY FAMILY ===")
prefixes = ["Paley", "CyclicT", "Circ", "Lex", "Petersen", "Grotzsch", "Chvatal", "Myc_K4", "MinCand"]
for pref in prefixes:
    sub = [r for r in results if r[1].startswith(pref)]
    if sub:
        r = sub[0]
        val, name, n, m, nq, nmc, ok, f, mu = r
        supp = sum(1 for x in f if x > 1e-6)
        print(f"{pref:10s}: min val={val:.8f}  n={n:2d} m={m:3d} supp(f)={supp:2d} |mu|={len(mu):2d}  ({name})")
