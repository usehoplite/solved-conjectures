#!/usr/bin/env python3
"""Exact certificates for the equality-case reduction, not a conjecture test."""

from itertools import product

from induction_probe import Digraph, attach_leaves, bits, cycle, from_edges


def minimum_kernels(graph):
    kernels = list(graph.quasi_kernels(graph.full))
    size = min(q.bit_count() for q in kernels)
    return size, [q for q in kernels if q.bit_count() == size]


def disjoint_double(graph):
    return Digraph(graph.out + tuple(row << graph.n for row in graph.out))


def check_padding():
    checked = 0
    for graph in (cycle(2), cycle(3), cycle(4), cycle(5)):
        size, kernels = minimum_kernels(graph)
        doubled = disjoint_double(graph)
        doubled_size, _ = minimum_kernels(doubled)
        assert doubled_size == 2 * size
        for q in kernels:
            for p in bits(q):
                for count in (1, 2, 3):
                    weights = tuple(count if v == p else 0 for v in range(graph.n))
                    padded, groups = attach_leaves(graph, weights)
                    actual_size, _ = minimum_kernels(padded)
                    independent = (q & ~(1 << p)) | groups[p]
                    assert actual_size == size and padded.quasi(q)
                    assert padded.independent(independent)
                    assert independent.bit_count() == size - 1 + count
                    checked += 1
    # Check the counterexample-to-equality arithmetic on hypothetical parameters,
    # without asserting that a digraph realizing those parameters exists.
    arithmetic = 0
    for n in range(1, 31):
        for gamma in range(n // 2 + 1, n + 1):
            leaves = 4 * gamma - 2 * n
            assert leaves >= 2
            assert 2 * n + leaves == 4 * gamma
            assert 2 * gamma - 1 + leaves > 2 * gamma
            arithmetic += 1
    print(f"Leaf padding: {checked} graph certificates; {arithmetic} hypothetical integer cases.")


def regular_tournament(r):
    n = 2 * r + 1
    return from_edges(n, ((v, (v + step) % n) for v in range(n)
                          for step in range(1, r + 1)))


def check_hairy_regular():
    checked = 0
    for r, choices in ((1, range(4)), (2, range(2))):
        core = regular_tournament(r)
        for weights in product(choices, repeat=core.n):
            graph, groups = attach_leaves(core, weights)
            actual, _ = minimum_kernels(graph)
            costs = []
            for v in range(core.n):
                assert core.quasi(1 << v)
                incoming = [u for u in range(core.n) if core.out[u] & (1 << v)]
                q = 1 << v
                for u in incoming:
                    q |= groups[u]
                assert graph.quasi(q)
                costs.append(1 + sum(weights[u] for u in incoming))
            assert actual == min(costs)
            assert sum(costs) == core.n + r * sum(weights)
            assert 2 * actual < graph.n
            checked += 1
    print(f"Regular-tournament leaf bundles: {checked} exact minimum and strict-slack certificates.")


if __name__ == "__main__":
    check_padding()
    check_hairy_regular()
    print("No graph violating SQK or the equality implication is supplied or inferred.")
