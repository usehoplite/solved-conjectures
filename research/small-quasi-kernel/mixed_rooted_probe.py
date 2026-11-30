#!/usr/bin/env python3
"""Rational dual certificates for mixed rooted quasi-kernel reciprocity."""
from fractions import Fraction as F
from itertools import combinations
import json
from weighted_probe import graph, arcs, bits, maximal_quasi_kernels, paley


def maximize(c, rows, rhs):
    """Primal simplex with nonnegative RHS and Bland's pivot rule."""
    m, n = len(rows), len(c)
    assert len(rhs) == m and all(len(row) == n for row in rows)
    assert all(b >= 0 for b in rhs)
    tab = [[F(x) for x in row] + [F(i == j) for j in range(m)] + [F(b)]
           for i, (row, b) in enumerate(zip(rows, rhs))]
    tab.append([-F(x) for x in c] + [F(0)] * (m + 1))
    basis = list(range(n, n + m))
    pivots = 0
    while True:
        entering = next((j for j, x in enumerate(tab[-1][:-1]) if x < 0), None)
        if entering is None:
            solution = [F(0)] * n
            for i, b in enumerate(basis):
                if b < n:
                    solution[b] = tab[i][-1]
            assert all(sum(F(a)*x for a,x in zip(row,solution)) <= b for row,b in zip(rows,rhs))
            assert sum(F(a)*x for a,x in zip(c,solution)) == tab[-1][-1]
            multipliers = tab[-1][n:n+m]
            assert all(z >= 0 for z in multipliers)
            assert all(sum(multipliers[i]*rows[i][j] for i in range(m)) >= c[j] for j in range(n))
            assert sum(z*b for z,b in zip(multipliers,rhs)) == tab[-1][-1]
            return tab[-1][-1], solution, pivots, multipliers
        candidates = [i for i in range(m) if tab[i][entering] > 0]
        assert candidates, 'unexpected unbounded dual'
        leaving = min(candidates, key=lambda i: (tab[i][-1] / tab[i][entering], basis[i]))
        pivot = tab[leaving][entering]
        tab[leaving] = [x / pivot for x in tab[leaving]]
        for i in range(m + 1):
            if i != leaving and tab[i][entering]:
                scale = tab[i][entering]
                tab[i] = [x - scale*y for x,y in zip(tab[i],tab[leaving])]
        basis[leaving] = entering
        pivots += 1


def coverage_dual(n, covers):
    covers = sorted(set(covers))
    covers = [c for c in covers if not any(c != d and c & d == c for d in covers)]
    domains = [[c for c in covers if c >> v & 1] for v in range(n)]
    assert all(domains)
    pairs = list(combinations(range(n), 2))
    k = len(pairs)
    rows = []
    for v, domain in enumerate(domains):
        for cover in domain:
            row = [int((a == v and cover >> b & 1) or (b == v and cover >> a & 1))
                   for a,b in pairs] + [-int(u == v) for u in range(n)]
            rows.append(row)
    rows.append([1] * k + [0] * n)
    value, solution, pivots, multipliers = maximize([1] * k + [-1] * n, rows, [0]*(len(rows)-1)+[1])
    weights = solution[:k]
    maxima = [max(sum(w for (a,b),w in zip(pairs,weights)
                      if (a == v and c >> b & 1) or (b == v and c >> a & 1))
                  for c in domain) for v,domain in enumerate(domains)]
    assert sum(weights)-sum(maxima) == value
    if value == 0:
        rooted=[]; i=0
        for domain in domains:
            mass={c:multipliers[i+j] for j,c in enumerate(domain)}
            i+=len(domain)
            assert sum(mass.values()) <= 1
            mass[domain[0]] += 1-sum(mass.values())
            rooted.append(mass)
        assert all(all(p >= 0 for p in mass.values()) and sum(mass.values()) == 1
                   for mass in rooted)
        assert all(sum(p for c,p in rooted[v].items() if c>>v&1)==1 for v in range(n))
        assert all(sum(p for c,p in rooted[v].items() if c>>u&1)+sum(p for c,p in rooted[u].items() if c>>v&1)>=1 for u,v in pairs)
    return {'n': n, 'covers': len(covers), 'constraints': len(rows),
            'pivots': pivots, 'obstruction_gap': str(value),
            'edge_weights': [(a,b,str(w)) for (a,b),w in zip(pairs,weights) if w],
            'root_maxima': list(map(str,maxima)),
            'rooted_certificate': ([[[c,str(p)] for c,p in mass.items() if p] for mass in rooted]
                                   if value == 0 else None)}


def dual(out):
    return coverage_dual(len(out), [c for _, c in maximal_quasi_kernels(out)])


def strong(out):
    full = (1<<len(out))-1
    for v in range(len(out)):
        seen=1<<v
        while True:
            nxt=seen
            for u in bits(seen): nxt |=out[u]
            if nxt==seen: break
            seen=nxt
        if seen!=full:return False
    return True


def families():
    for p in (3,7):
        t=paley(p)
        for bridge in ('digon','oriented'):
            edges=[(0,1),(1,2),(2,0)]+[(u+3,v+3) for u,v in arcs(t)]
            edges += [(0,3),(3,0)] if bridge=='digon' else [(3,0),(0,4)]
            yield f'triangle_paley{p}_{bridge}', graph(p+3,edges)
    # Strong blowups of odd directed cycles; all arcs between consecutive classes.
    for sizes in ((1,1,2),(1,2,3),(2,2,2),(1,1,1,1,2),(2,1,2,1,2)):
        groups=[];start=0
        for size in sizes:
            groups.append(list(range(start,start+size)));start+=size
        yield 'cycle_blowup_'+str(sizes), graph(start,[(u,v) for i,g in enumerate(groups)
                                                   for u in g for v in groups[(i+1)%len(groups)]])



def bridge_certificate(p):
    """Explicit mixed-rooted measures; no optimizer is involved."""
    from weighted_probe import neighborhoods
    t = paley(p)
    assert p >= 7 and t[0] & 2
    out = graph(p+3, [(0,1),(1,2),(2,0),(3,0),(0,4)]
                + [(u+3,v+3) for u,v in arcs(t)])
    assert strong(out)
    rooted = []
    for root in range(p+3):
        if root == 0:
            qs = [(1<<0)|(1<<(v+3)) for v in range(p) if v not in (0,1)]
        elif root in (1,2):
            qs = [(1<<root)|(1<<(v+3)) for v in range(p)]
        else:
            qs = [(1<<root)|(1<<u) for u in ((1,2) if root in (3,4) else (0,1,2))]
        measures = []
        for q in qs:
            assert q>>root&1
            assert all(not(out[u]&q) for u in bits(q))
            closed,reach = neighborhoods(out,q)
            assert reach==(1<<(p+3))-1
            measures.append((closed,F(1,len(qs))))
        rooted.append(measures)
    a = [[sum(prob for cover,prob in rooted[v] if cover>>u&1)
          for u in range(p+3)] for v in range(p+3)]
    assert all(a[v][v]==1 for v in range(p+3))
    assert all(a[u][v]+a[v][u]>=1 for u,v in combinations(range(p+3),2))
    crossmin=min(a[u][v]+a[v][u] for u in range(3) for v in range(3,p+3))
    return {'name':f'explicit_regular_bridge_Paley{p}', 'n':p+3,
            'rooted_mass_is_one':True,'all_pair_constraints_checked':True,
            'minimum_cross_pair_sum':str(crossmin)}


if __name__=='__main__':
    abstract = coverage_dual(4, [(1<<u)|(1<<v) for u,v in combinations(range(4),2)])
    assert abstract['obstruction_gap'] == '1/3'
    print(json.dumps({'name':'abstract_two_subsets_not_a_digraph', **abstract}), flush=True)
    for name,out in families():
        assert strong(out)
        result = dual(out)
        assert result['obstruction_gap'] == '0'
        print(json.dumps({'name':name,**result}),flush=True)

    for p, expected in ((7, '16/15'), (19, '39/38'), (67, '135/134')):
        result = bridge_certificate(p)
        assert result['minimum_cross_pair_sum'] == expected
        print(json.dumps(result),flush=True)
