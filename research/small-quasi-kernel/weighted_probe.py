#!/usr/bin/env python3
"""Exact certificates for rejected global weighted quasi-kernel strategies."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from random import Random
from typing import Iterator


Digraph = tuple[int, ...]


def bits(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n: int, arcs: list[tuple[int, int]]) -> Digraph:
    out = [0] * n
    for u, v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        out[u] |= 1 << v
    return tuple(out)


def arcs(out: Digraph) -> list[tuple[int, int]]:
    return [(u, v) for u, row in enumerate(out) for v in bits(row)]


def neighborhoods(out: Digraph, q: int) -> tuple[int, int]:
    closed = q
    for v in bits(q):
        closed |= out[v]
    reach = closed
    for v in bits(closed):
        reach |= out[v]
    return closed, reach


def quasi_kernels(out: Digraph) -> list[tuple[int, int]]:
    full = (1 << len(out)) - 1
    answer = []
    for q in range(full + 1):
        if any(out[v] & q for v in bits(q)):
            continue
        closed, reach = neighborhoods(out, q)
        if reach == full:
            answer.append((q, closed))
    assert answer
    return answer


def maximal_quasi_kernels(out: Digraph) -> list[tuple[int, int]]:
    """Enumerate maximal independent sets, then retain the complete Qs."""
    n = len(out)
    full = (1 << n) - 1
    compatible = [full ^ ((1 << v) | out[v]) for v in range(n)]
    for u, row in enumerate(out):
        for v in bits(row):
            compatible[v] &= ~(1 << u)
    answer = []

    def visit(q: int, candidates: int, excluded: int) -> None:
        if not candidates and not excluded:
            closed, reach = neighborhoods(out, q)
            if reach == full:
                answer.append((q, closed))
            return
        union = candidates | excluded
        pivot = max(bits(union), key=lambda u: (candidates & compatible[u]).bit_count())
        for v in list(bits(candidates & ~compatible[pivot])):
            visit(q | (1 << v), candidates & compatible[v], excluded & compatible[v])
            candidates &= ~(1 << v)
            excluded |= 1 << v

    visit(0, full, 0)
    assert answer
    return answer


def source_free(out: Digraph) -> bool:
    incoming = 0
    for row in out:
        incoming |= row
    return incoming == (1 << len(out)) - 1


def reciprocal_selector(out: Digraph) -> tuple[int, ...] | None:
    """Return coverage masks C_v; None means this finite CSP is infeasible."""
    n = len(out)
    covers = sorted(set(c for _, c in maximal_quasi_kernels(out)))
    covers = [c for c in covers if not any(c != d and c & d == c for d in covers)]
    domains = tuple(tuple(c for c in covers if c >> v & 1) for v in range(n))

    def solve(ds: tuple[tuple[int, ...], ...], assigned: tuple[int, ...]):
        pending = [v for v in range(n) if assigned[v] < 0]
        if not pending:
            return assigned
        v = min(pending, key=lambda u: len(ds[u]))
        for c in ds[v]:
            nxt = list(ds)
            valid = True
            for u in pending:
                if u != v and not (c >> u & 1):
                    nxt[u] = tuple(d for d in ds[u] if d >> v & 1)
                    if not nxt[u]:
                        valid = False
                        break
            if valid:
                a = list(assigned)
                a[v] = c
                ans = solve(tuple(nxt), tuple(a))
                if ans is not None:
                    return ans
        return None

    return solve(domains, (-1,) * n)


def check_selector(out: Digraph, selector: tuple[int, ...]) -> None:
    covers = {c for _, c in maximal_quasi_kernels(out)}
    n = len(out)
    assert len(selector) == n and all(c in covers for c in selector)
    assert all(selector[v] >> v & 1 for v in range(n))
    assert all((selector[u] >> v & 1) or (selector[v] >> u & 1)
               for u in range(n) for v in range(n))


def paley(p: int) -> Digraph:
    residues = {x * x % p for x in range(1, p)}
    assert p % 4 == 3 and len(residues) == (p - 1) // 2
    out = graph(p, [(v, (v + d) % p) for v in range(p) for d in residues])
    assert all(((out[u] >> v) & 1) + ((out[v] >> u) & 1) == 1
               for u in range(p) for v in range(u + 1, p))
    return out


def disjoint_union(left: Digraph, right: Digraph) -> Digraph:
    shift = len(left)
    return graph(shift + len(right), arcs(left) + [(u + shift, v + shift) for u, v in arcs(right)])


def uniform_marginals(out: Digraph, qks: list[tuple[int, int]]) -> list[Fraction]:
    return [Fraction(sum(c >> v & 1 for _, c in qks), len(qks)) for v in range(len(out))]


def verify_small() -> dict:
    total = 0
    sourcefree = 0
    for n in range(5):
        possible = [(u, v) for u in range(n) for v in range(n) if u != v]
        for edge_bits in range(1 << len(possible)):
            out = graph(n, [e for i, e in enumerate(possible) if edge_bits >> i & 1])
            qks = quasi_kernels(out)
            expected = {q for q, _ in qks
                        if not any(q != r and q & r == q for r, _ in qks)}
            assert {q for q, _ in maximal_quasi_kernels(out)} == expected
            total += 1
            if source_free(out):
                sourcefree += 1
                selector = reciprocal_selector(out)
                assert selector is not None
                check_selector(out, selector)
    assert (total, sourcefree) == (4166, 2430)
    return {'all_digraphs_checked': total, 'sourcefree_reciprocal_passes': sourcefree}


def verify_global_rules() -> dict:
    fractions = []
    for r in range(1, 5):
        t = 2 * r + 1
        out = graph(t + 2, [(0, v) for v in range(2, t + 2)]
                    + [(v, 1) for v in range(2, t + 2)] + [(1, 0)]
                    + [(v + 2, (v + d) % t + 2) for v in range(t) for d in range(1, r + 1)])
        qks = quasi_kernels(out)
        assert source_free(out) and len(qks) == t + 2
        assert all(q.bit_count() == 1 for q, _ in qks)
        probability = uniform_marginals(out, qks)[0]
        assert probability == Fraction(2, t + 2)
        fractions.append(str(probability))
    minimum_trap = graph(4, [(0, 1), (0, 2), (1, 3), (2, 0)])
    qks = quasi_kernels(minimum_trap)
    minimum = min(q.bit_count() for q, _ in qks)
    restricted = [(q, c) for q, c in qks if q.bit_count() == minimum]
    assert source_free(minimum_trap) and restricted == [(1, 7)]
    assert all(not (c >> 3 & 1) for _, c in restricted)
    assert any(c == 15 for _, c in qks)
    p7 = paley(7)
    qks7 = quasi_kernels(p7)
    assert len(qks7) == 7 and all(q.bit_count() == 1 for q, _ in qks7)
    assert uniform_marginals(p7, qks7) == [Fraction(4, 7)] * 7
    assert all((c | d) != 127 for _, c in qks7 for _, d in qks7)
    assert max((c | d).bit_count() for _, c in qks7 for _, d in qks7) == 6
    return {'uniform_family_r_1_to_4': fractions,
            'minimum_size_support_weighted_coverage': '0',
            'Paley7_two_support_maximum_covered_vertices': 6}


def verify_reciprocal_obstruction() -> dict:
    t = paley(19)
    full = (1 << 19) - 1
    tq = maximal_quasi_kernels(t)
    assert len(tq) == 19 and all(q.bit_count() == 1 and c.bit_count() == 10 for q, c in tq)
    histogram = Counter(neighborhoods(t, sum(1 << v for v in triple))[0].bit_count()
                        for triple in combinations(range(19), 3))
    assert histogram == {16: 57, 17: 513, 18: 399}
    dominating_four = sum(1 << v for v in (0, 1, 2, 8))
    assert neighborhoods(t, dominating_four)[0] == full
    triangle = graph(3, [(0, 1), (1, 2), (2, 0)])
    out = disjoint_union(triangle, t)
    qks = maximal_quasi_kernels(out)
    expected_q = {(1 << u) | (1 << (v + 3)) for u in range(3) for v in range(19)}
    assert source_free(out) and {q for q, _ in qks} == expected_q
    assert all((c & 7).bit_count() == 2 for _, c in qks)
    marginals = uniform_marginals(out, qks)
    assert marginals == [Fraction(2, 3)] * 3 + [Fraction(10, 19)] * 19
    # Any purported reciprocal selector yields three T vertices covering T.
    for selected in combinations(range(19), 3):
        assert neighborhoods(t, sum(1 << v for v in selected))[0] != full
    # Repeated choices only reduce coverage; they are included explicitly too.
    for size in (1, 2):
        assert all(neighborhoods(t, sum(1 << v for v in selected))[0] != full
                   for selected in combinations(range(19), size))
    with_sink = graph(23, arcs(out) + [(v, 22) for v in range(22)])
    sink_qks = maximal_quasi_kernels(with_sink)
    assert source_free(with_sink) and {q for q, _ in sink_qks} == expected_q
    assert uniform_marginals(with_sink, sink_qks) == marginals + [Fraction(1)]
    # Mixed rooted reciprocity survives: fix the root's own tournament vertex.
    a = []
    for root in range(22):
        choices = [(q, c) for q, c in qks if q >> root & 1]
        assert len(choices) == (19 if root < 3 else 3)
        a.append(uniform_marginals(out, choices))
    assert all(a[v][v] == 1 for v in range(22))
    assert all(a[v][u] + a[u][v] >= 1 for u in range(22) for v in range(22))
    return {'Paley19_residues': list(bits(t[0])),
            'triple_coverage_histogram': dict(sorted(histogram.items())),
            'dominating_four': [0, 1, 2, 8],
            'disjoint_graph_vertices': len(out), 'complete_quasi_kernels': len(qks),
            'coverage_marginals': {'triangle': '2/3', 'Paley19': '10/19'},
            'weakly_connected_sink_extension_checked': True,
            'mixed_rooted_reciprocity_certificate_checked': True}


def search_reciprocal(seed: int, samples: int) -> dict:
    rng = Random(seed)
    tested = 0
    for n in range(4, 12):
        for trial in range(samples):
            denominator = (3, 4, 5, 6)[trial % 4]
            out = graph(n, [(u, v) for u in range(n) for v in range(n)
                            if u != v and rng.randrange(denominator) == 0])
            if not source_free(out):
                continue
            tested += 1
            selector = reciprocal_selector(out)
            if selector is None:
                return {'tested': tested, 'counterexample_arcs': arcs(out), 'n': n}
            check_selector(out, selector)
    return {'tested': tested, 'counterexample_found': False, 'seed': seed,
            'samples_per_order': samples, 'order_range': [4, 11]}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--search-samples', type=int, default=0)
    parser.add_argument('--seed', type=int, default=258791)
    args = parser.parse_args()
    assert args.search_samples >= 0
    result = {'small_enumerator_check': verify_small(),
              'rejected_global_rules': verify_global_rules(),
              'reciprocal_obstruction': verify_reciprocal_obstruction()}
    if args.search_samples:
        result['historical_random_screen'] = search_reciprocal(args.seed, args.search_samples)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
