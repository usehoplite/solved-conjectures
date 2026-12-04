#!/usr/bin/env python3
"""Explore constructions for Target 2: oriented SF passing Thm 2.1+ ^ Hit-Cap ^ True Clean-Dom."""
import sys
sys.path.insert(0, "scratch/sqk-lane-hitcap-cleandom-and-sf-dout6")
from audit_l165 import greedy_peel

def check_digraph(name, n, out_adj, modes=("min", "max", "min_dout", "max_dout")):
    in_adj = [set() for _ in range(n)]
    digons = 0
    for u in range(n):
        for v in out_adj[u]:
            assert u != v, "loop!"
            in_adj[v].add(u)
            if u in out_adj[v]:
                digons += 1
    sinks = sum(1 for u in range(n) if not out_adj[u])
    sources = sum(1 for u in range(n) if not in_adj[u])
    dmax_out = max(len(out_adj[u]) for u in range(n))
    dmax_in = max(len(in_adj[u]) for u in range(n))
    e = 1 if n % 2 == 0 else 0

    min_margin = 10**9
    thm21_fails = 0
    hit_fails = 0
    cd_fails = 0
    fail_examples = {}

    for mode in modes:
        for v in range(n):
            res = greedy_peel(n, out_adj, in_adj, {v}, mode)
            margin = len(res["S_rem"]) - (len(out_adj[v]) + 2 + e + (len(res["P0"]) - len(res["Q0"])) + len(res["I_cov"]))
            if margin < min_margin:
                min_margin = margin
            if margin < 0:
                thm21_fails += 1
                fail_examples.setdefault("thm21", (mode, v, margin, len(out_adj[v]), len(res["S_rem"]), len(res["P0"])-len(res["Q0"]), len(res["I_cov"])))
            if not (in_adj[v] & (res["Q0"] | res["R_sf"])):
                hit_fails += 1
                fail_examples.setdefault("hit", (mode, v, len(in_adj[v])))
            cov = set()
            for x in res["S_iso_all"]:
                cov |= out_adj[x]
            if out_adj[v] <= cov:
                cd_fails += 1
                fail_examples.setdefault("cd", (mode, v, len(res["S_rem"]), len(res["I_cov"])))

    print(f"{name}: n={n}({'even' if e else 'odd'}) D+={dmax_out} D-={dmax_in} digons={digons} sinks={sinks} sources={sources} | "
          f"min21+={min_margin} thm21_f={thm21_fails} hit_f={hit_fails} cd_f={cd_fails}")
    if fail_examples:
        print("  examples:", fail_examples)
    return (digons == 0 and sinks == 0 and sources == 0 and thm21_fails == 0 and hit_fails == 0 and cd_fails == 0)


def build_h_in_q0(k, m, L):
    """
    Idea: k blocks c in Z_k.
    Each block has:
      H_c: m hubs h_{c,j}
      L_{c,j}: L leaves l_{c,j,t}
      G_c: m guards g_{c,j}
    Want: at leaf v = l_{c,j,t}, N^-(h_{c,j}) <= N^+(v) so h_{c,j} in Q_0(v)!
    Let N^-(h_{c,j}) = H_{c-1} (only!).
    Then l_{c,j,t} -> H_{c-1} u {g_{c,j}}?
    Wait: if l_{c,j,t} -> H_{c-1}, then N^-(h_{c-1,j'}) includes L_{c,*}, too big!
    Instead, try TWO-TYPE cycle: H_c -> L_{c,*} and H_c -> B_c?
    Wait: let's first test the EXACT idea where:
      - H_c -> H_{c+1} u L_{c,j}
      - l_{c,j,t} -> (H_c \ {h_{c,j}}) u {g_{c,j}}  [original G_guard_cycle]
    vs
      - H_c -> H_{c+1} u L_{c,j}
      - l_{c,j,t} -> H_{c-1} u {g_{c,j}}  (only if g_{c,j} -> g_{c-1,j} u H_{c+1})
    """
    # Map vertices
    idx = {}
    cnt = 0
    for c in range(k):
        for j in range(m):
            idx[("H", c, j)] = cnt; cnt += 1
        for j in range(m):
            idx[("G", c, j)] = cnt; cnt += 1
        for j in range(m):
            for t in range(L):
                idx[("L", c, j, t)] = cnt; cnt += 1
    out = [set() for _ in range(cnt)]
    def add(u, v): out[idx[u]].add(idx[v])
    for c in range(k):
        cp = (c + 1) % k
        cm = (c - 1) % k
        for j in range(m):
            # h_{c,j} -> H_{c+1} u L_{c,j}
            for j2 in range(m):
                add(("H", c, j), ("H", cp, j2))
            for t in range(L):
                add(("H", c, j), ("L", c, j, t))
            # g_{c,j} -> H_{c+1} u {g_{c-1,j}}
            for j2 in range(m):
                add(("G", c, j), ("H", cp, j2))
            add(("G", c, j), ("G", cm, j))
            # l_{c,j,t} -> H_{c-1} u {g_{c,j}}
            for t in range(L):
                for j2 in range(m):
                    add(("L", c, j, t), ("H", cm, j2))
                add(("L", c, j, t), ("G", c, j))
    return cnt, out


def build_pair_leaves(k, m, L):
    """
    Pair-leaves: each leaf l_{c, (a,b), t} has 2 parents {h_{c,a}, h_{c,b}}!
    And points to (H_c \ {h_{c,a}, h_{c,b}}) u {g_{c, (a,b)}}?
    Wait: as we noticed, if it points to ALL of H_c \ {a,b}, then both a and b get peeled!
    What if we use 3-regular / tournament-like out-neighborhoods, OR test pair-leaves first to see?
    """
    pairs = [(a, b) for a in range(m) for b in range(a + 1, m)]
    idx = {}
    cnt = 0
    for c in range(k):
        for j in range(m):
            idx[("H", c, j)] = cnt; cnt += 1
        for p in pairs:
            idx[("G", c, p)] = cnt; cnt += 1
            for t in range(L):
                idx[("L", c, p, t)] = cnt; cnt += 1
    out = [set() for _ in range(cnt)]
    def add(u, v): out[idx[u]].add(idx[v])
    for c in range(k):
        cp = (c + 1) % k
        cm = (c - 1) % k
        for j in range(m):
            for j2 in range(m):
                add(("H", c, j), ("H", cp, j2))
        for p in pairs:
            a, b = p
            for t in range(L):
                add(("H", c, a), ("L", c, p, t))
                add(("H", c, b), ("L", c, p, t))
                for j2 in range(m):
                    if j2 != a and j2 != b:
                        add(("L", c, p, t), ("H", c, j2))
                add(("L", c, p, t), ("G", c, p))
            for j2 in range(m):
                add(("G", c, p), ("H", cp, j2))
            add(("G", c, p), ("G", cm, p))
    return cnt, out


def build_anchor_guard_cycle(k, m, L):
    """
    What if we have k blocks, and in block c:
      H_c (m hubs), A_c (m anchors), G_c (m guards), L_{c,j} (L leaves).
      h_{c,j} -> H_{c+1} u L_{c,j}
      a_{c,j} -> A_{c+1} u L_{c,j}   (so l_{c,j,t} has 2 parents: h_{c,j} and a_{c,j}!)
      Now at v = l_{0,0,0}, we want l_{0,j,t} (j!=0) to become sources, so v -> H_0\{0} u A_0\{0} u {g_{0,0}}.
      Wait: then l_{0,j,t} points to h_{0,0} AND a_{0,0} unless we break symmetry!
      Wait: what if l_{c,j,t} ONLY points to H_c\{h_{c,j}} u {a_{c, j+1}, ...}?
      If l_{c,j,t} points to H_c\{h_{c,j}} u A_c\{a_{c,j}}, both h_{0,0} and a_{0,0} get peeled.
    Let's test the ASYMMETRIC hub-leaf tournament J(j) = {j+1, ..., j+r} on Z_m!
    """
    assert m % 2 == 1
    r = (m - 1) // 2
    idx = {}
    cnt = 0
    for c in range(k):
        for j in range(m):
            idx[("H", c, j)] = cnt; cnt += 1
            idx[("G", c, j)] = cnt; cnt += 1
            for t in range(L):
                idx[("L", c, j, t)] = cnt; cnt += 1
    out = [set() for _ in range(cnt)]
    def add(u, v): out[idx[u]].add(idx[v])
    for c in range(k):
        cp = (c + 1) % k
        cm = (c - 1) % k
        for j in range(m):
            for j2 in range(m):
                add(("H", c, j), ("H", cp, j2))
                add(("G", c, j), ("H", cp, j2))
            add(("G", c, j), ("G", cm, j))
            for t in range(L):
                add(("H", c, j), ("L", c, j, t))
                for d in range(1, r + 1):
                    add(("L", c, j, t), ("H", c, (j + d) % m))
                add(("L", c, j, t), ("G", c, j))
    return cnt, out


for name, fn in [
    ("h_in_q0(3,3,7)", lambda: build_h_in_q0(3, 3, 7)),
    ("pair_leaves(3,4,3)", lambda: build_pair_leaves(3, 4, 3)),
    ("asym_tourn(3,5,5)", lambda: build_anchor_guard_cycle(3, 5, 5)),
]:
    n, out = fn()
    check_digraph(name, n, out)
