#!/usr/bin/env python3
"""Exact certificate for KP-first bonus restriction failure, not the true dual."""
from itertools import combinations


def carousel(n):
    return [{(v + d) % n for d in range(1, (n + 1) // 2)} for v in range(n)]


def transitive(out, selected):
    remaining = set(selected)
    while remaining:
        sources = [v for v in remaining if remaining - {v} <= out[v]]
        if not sources:
            return False
        remaining.remove(sources[0])
    return True


def main():
    residues = {x * x % 19 for x in range(1, 19)}
    c = [{(v + d) % 19 for d in residues} for v in range(19)]
    witness = {0, 1, 3, 4, 9}
    assert transitive(c, witness)
    checked = 0
    for xs in combinations(range(19), 6):
        assert not transitive(c, xs)
        checked += 1
    assert checked == 27132
    modules = [carousel(13), carousel(11), c]
    sizes, alphas, starts = [13, 11, 19], [7, 6, 5], [0, 13, 24]
    for out, alpha in zip(modules, alphas):
        assert all(len(row) == (len(out) - 1) // 2 for row in out)
        if len(out) != 19:
            assert transitive(out, range(alpha))
            assert alpha == 1 + len(out[0])
    out = [set() for _ in range(43)]
    for i, module in enumerate(modules):
        nxt = (i + 1) % 3
        for v, row in enumerate(module):
            out[starts[i] + v] = {starts[i] + u for u in row} | set(
                range(starts[nxt], starts[nxt] + sizes[nxt]))
    assert all((v in out[u]) != (u in out[v]) for u, v in combinations(range(43), 2))
    covers = [{v} | row for v, row in enumerate(out)]
    assert all(set.union(cover, *(out[u] for u in cover)) == set(range(43))
               for cover in covers)
    assert [len(covers[s]) for s in starts] == [18, 25, 23]
    actual = [max(len(cover) - 1 for cover in covers if v in cover) for v in range(43)]
    assert actual == [22] * 13 + [24] * 30
    restricted = []
    for i, n in enumerate(sizes):
        pair_sizes = {j: alphas[i] + alphas[j] for j in range(3) if j != i}
        best = max(pair_sizes.values())
        partners = [j for j, size in pair_sizes.items() if size == best]
        assert len(partners) == 1
        j = partners[0]
        source_module = i if (i + 1) % 3 == j else j
        value = len(covers[starts[source_module]]) - 1
        restricted.extend([value] * n)
    assert restricted == [17] * 24 + [22] * 19
    assert sum(restricted) == 826 < 903 == 43 * 42 // 2
    assert sum(actual) == 1006
    assert all(u in covers[v] or v in covers[u] for u, v in combinations(range(43), 2))
    print('Paley19: transitive five-set', sorted(witness), '; all', checked, 'six-sets fail.')
    print('43-vertex oriented tournament: every singleton is a complete quasi-kernel.')
    print('Restricted root values: A/B=17, C=22; total826 < edge weight903; deficit77.')
    print('Actual root maxima: A=22, B/C=24; total1006 >=903.')
    print('Own-root singleton selectors satisfy every reciprocal pair.')


if __name__ == '__main__':
    main()
