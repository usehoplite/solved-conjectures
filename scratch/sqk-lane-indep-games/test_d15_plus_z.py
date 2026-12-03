import subprocess

def build_d15_plus_z(variant=0):
    names = ['v'] + [f'u{i}' for i in range(4)] + [f'a{i}' for i in range(5)] + [f'b{i}' for i in range(5)] + ['z']
    idx = {nm: i for i, nm in enumerate(names)}
    n = len(names)
    arcs = set()
    def add(x, y): arcs.add((idx[x], idx[y]))

    for i in range(5): add('v', f'a{i}')
    for i in range(4):
        add(f'u{i}', 'v')
        for k in range(5): add(f'u{i}', f'b{k}')
    for x, y in [('u0','u1'), ('u0','u2'), ('u1','u2'), ('u1','u3'), ('u2','u3'), ('u3','u0')]:
        add(x, y)
    u_beats = {0: {0, 1}, 1: {2, 3}, 2: {4, 0, 1}, 3: {2, 3, 4}}
    for i in range(4):
        for k in range(5):
            if k in u_beats[i]: add(f'u{i}', f'a{k}')
            else: add(f'a{k}', f'u{i}')
    for k in range(5):
        for step in (1, 2):
            l = (k + step) % 5
            add(f'a{k}', f'a{l}'); add(f'b{k}', f'b{l}')
            add(f'a{k}', f'b{l}'); add(f'b{k}', f'a{l}')

    # z non-adjacent to v!
    for i in range(4):
        add(f'u{i}', 'z')
    if variant == 0:
        # z beats all a_k and b_k
        for k in range(5):
            add('z', f'a{k}')
            add('z', f'b{k}')
    elif variant == 1:
        # z beats all a_k, non-adjacent to b_k (so z is a twin of v!)
        for k in range(5):
            add('z', f'a{k}')
    elif variant == 2:
        # z beats all a_k, and for b_k: z beats b0,b2,b4 and b1,b3 beat z? No, try z beats b_k only for k in {0,2,3,4}, b1->z
        for k in range(5):
            add('z', f'a{k}')
            if k == 1: add(f'b{k}', 'z')
            else: add('z', f'b{k}')
    return names, n, arcs

for var in [0, 1, 2]:
    names, n, arcs = build_d15_plus_z(var)
    fname = f"scratch/sqk-lane-indep-games/D15z_{var}.txt"
    with open(fname, "w") as f:
        f.write(f"{n} {len(arcs)}\n")
        for u, v in sorted(arcs):
            f.write(f"{u} {v}\n")
    print(f"=== Variant {var} ===")
    subprocess.run(["./scratch/sqk-lane-indep-games/solve_file", fname], check=True)
