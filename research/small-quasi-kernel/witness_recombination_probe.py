#!/usr/bin/env python3
"""Exact certificates for general mixed-CNF witness recombination gadgets."""

from itertools import product
from itertools import combinations

from exchange_probe import Digraph, reference_quasi_kernel, vertices


def build(variable_count, clauses):
    if variable_count < 1:
        raise ValueError("At least one variable is required")
    for negative, positive in clauses:
        if not negative or not positive or set(negative) & set(positive):
            raise ValueError("Each clause needs nonempty disjoint signs")
        if any(not 0 <= i < variable_count for i in (*negative, *positive)):
            raise ValueError("Variable index out of range")
    n = variable_count
    clause_start = 4 * n
    hub = clause_start + len(clauses)
    out = [0] * (hub + 1)
    for i in range(n):
        q, p, a, b = i, n + i, 2 * n + i, 3 * n + i
        out[q] |= (1 << p) | (1 << a)
        out[p] |= (1 << q) | (1 << b)
        out[a] |= 1 << hub
        out[b] |= 1 << hub
        out[hub] |= (1 << q) | (1 << p)
    for j, (negative, positive) in enumerate(clauses):
        x = clause_start + j
        for i in negative:
            out[2 * n + i] |= 1 << x
        for i in positive:
            out[3 * n + i] |= 1 << x
        out[x] |= 1 << hub
    return Digraph(tuple(out))


def hybrid(n, assignment):
    return sum(1 << (n + i if bit else i) for i, bit in enumerate(assignment))


def satisfies(clauses, assignment):
    return all(any(not assignment[i] for i in negative)
               or any(assignment[i] for i in positive)
               for negative, positive in clauses)


def check(n, clauses, label):
    graph = build(n, clauses)
    hub = len(graph.out) - 1
    endpoint_mask = (1 << (2 * n)) - 1
    clause_mask = ((1 << len(clauses)) - 1) << (4 * n)
    intermediates = ((1 << (2 * n)) - 1) << (2 * n)
    assert all(graph.incoming)
    for start in range(len(graph.out)):
        reached = 1 << start
        while True:
            following = reached | graph.union(graph.out, reached)
            if following == reached:
                break
            reached = following
        assert reached == graph.full
    for i in range(n):
        assert graph.out[i] & endpoint_mask == 1 << (n + i)
        assert graph.out[n + i] & endpoint_mask == 1 << i
    assert graph.quasi_kernel(intermediates)
    assert reference_quasi_kernel(graph, intermediates)
    assert graph.coverage(intermediates) & clause_mask == clause_mask
    assert not graph.quasi_kernel(1 << hub)
    assert graph.out[hub] | graph.incoming[hub] == graph.full ^ (1 << hub)
    accepted = []
    for bits in product((0, 1), repeat=n):
        selected = hybrid(n, bits)
        assert graph.independent(selected)
        complete = graph.quasi_kernel(selected)
        assert complete == reference_quasi_kernel(graph, selected)
        assert complete == satisfies(clauses, bits)
        expected_coverage = endpoint_mask | sum(
            1 << (3 * n + i if bit else 2 * n + i)
            for i, bit in enumerate(bits))
        assert graph.coverage(selected) == expected_coverage
        assert not graph.coverage(selected) & (clause_mask | (1 << hub))
        reached = graph.union(graph.reach, selected)
        assert graph.full & ~reached & ~clause_mask == 0
        for j, (negative, positive) in enumerate(clauses):
            x = 4 * n + j
            actual = {u for u in range(2 * n) if graph.reach[u] >> x & 1}
            assert actual == set(negative) | {n + i for i in positive}
        if complete:
            accepted.append(bits)
            assert (graph.coverage(selected) & endpoint_mask).bit_count() == 2 * n
    assert (0,) * n in accepted and (1,) * n in accepted
    print(f"{label}: {len(graph.out)} vertices, {len(accepted)}/{2**n} feasible hybrids")
    return set(accepted)


def verify_lexicographic_optima():
    n = 3
    clauses = [((0,), (1, 2)), ((1, 2), (0,))]
    graph = build(n, clauses)
    endpoint_mask = (1 << (2 * n)) - 1
    best_sets = []
    for size in range(n + 1):
        for chosen in combinations(range(len(graph.out)), size):
            selected = sum(1 << v for v in chosen)
            if (graph.quasi_kernel(selected)
                    and graph.coverage(selected) & endpoint_mask == endpoint_mask):
                assert size == n
                best_sets.append(selected)
    expected = {hybrid(n, bits) for bits in product((0, 1), repeat=n)
                if satisfies(clauses, bits)}
    assert set(best_sets) == expected
    print("15-vertex fixture: exactly six minimum-size global endpoint-weight maximizers")


def main():
    accepted = check(3, [((0,), (1, 2)), ((1, 2), (0,))], "non-SCC clauses")
    assert (1, 0, 0) not in accepted and (0, 1, 1) not in accepted
    assert (1, 1, 0) in accepted and (1, 0, 1) in accepted
    assert (0, 1, 0) in accepted and (0, 0, 1) in accepted
    assert (0, 0, 0) in accepted
    majority = tuple(int(sum(bits[i] for bits in ((1, 1, 0), (1, 0, 1), (0, 0, 0))) >= 2)
                     for i in range(3))
    assert majority not in accepted
    for n in (2, 3, 5):
        clauses = [((i,), ((i + 1) % n,)) for i in range(n)]
        accepted = check(n, clauses, f"cyclic implication lock n={n}")
        assert accepted == {(0,) * n, (1,) * n}
    check(4, [((0, 2), (1, 3)), ((1,), (0, 2)), ((0, 3), (2,))],
          "mixed higher-arity certificate")
    verify_lexicographic_optima()
    print("PASS: exact clause realization, strong connectivity, coverage, and closure obstructions")


if __name__ == "__main__":
    main()
