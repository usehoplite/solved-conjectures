#!/usr/bin/env python3
"""Exact certificates for a completed-Q weighted residual-exchange barrier."""

from fractions import Fraction

from exchange_probe import Digraph, reference_quasi_kernel, vertices


def weight(weights, subset):
    return sum(weights[v] for v in vertices(subset))


def induced_quasi_kernels(graph, domain):
    labels = tuple(vertices(domain))
    induced = Digraph(tuple(sum(1 << j for j, v in enumerate(labels)
                                if graph.out[u] >> v & 1) for u in labels))
    return [sum(1 << labels[j] for j in vertices(q))
            for q in induced.quasi_kernels()]


def residual_lift(graph, q, r):
    return r | (q & ~graph.union(graph.out, r))


def fixture(r):
    order = 2 * r + 1
    core = ((1 << order) - 1) << 2
    outgoing = [2, core]
    for i in range(order):
        outgoing.append(1 | sum(1 << (2 + (i + j) % order)
                                for j in range(1, r + 1)))
    return Digraph(tuple(outgoing)), (0, 2 * r + 3) + (2,) * order


def check(r):
    graph, weights = fixture(r)
    n = len(graph.out)
    all_q = graph.quasi_kernels()
    assert all_q == [1 << v for v in range(n)]
    assert all_q == [q for q in range(graph.full + 1)
                     if reference_quasi_kernel(graph, q)]
    assert all(graph.incoming)
    assert all((graph.out[u] >> v & 1) + (graph.out[v] >> u & 1) == 1
               for u in range(n) for v in range(u))
    for u in range(n):
        assert graph.reach[u] == graph.full

    original = 1
    covered = graph.coverage(original)
    residual = graph.full & ~covered
    alternatives = induced_quasi_kernels(graph, residual)
    assert len(alternatives) == 2 * r + 1
    original_weight = weight(weights, covered)
    assert original_weight == 2 * r + 3
    assert sum(weights) == 6 * r + 5
    assert 2 * original_weight < sum(weights)
    assert all(weight(weights, graph.coverage(residual_lift(graph, original, alt)))
               == original_weight - 1 for alt in alternatives)
    assert weight(weights, graph.coverage(2)) == sum(weights)

    # Test the lift and gain-minus-loss identity for every complete Q in the fixture.
    checked = 0
    for q in all_q:
        cq = graph.coverage(q)
        f = graph.full & ~cq
        a = cq & ~q
        for alternative in induced_quasi_kernels(graph, f):
            kept = q & ~graph.union(graph.out, alternative)
            lifted = residual_lift(graph, q, alternative)
            cr = graph.coverage(alternative)
            ct = graph.coverage(kept)
            cl = graph.coverage(lifted)
            assert graph.quasi_kernel(lifted)
            assert reference_quasi_kernel(graph, lifted)
            assert q & ~cl == 0
            gain = f & cr
            loss = a & ~(cr | ct)
            assert cl & ~cq == gain
            assert cq & ~cl == loss
            assert weight(weights, cl) - weight(weights, cq) == (
                weight(weights, gain) - weight(weights, loss))
            checked += 1

    # The explicit residual uniform distribution satisfies half coverage exactly.
    residual_coverages = [graph.coverage(alt) & residual for alt in alternatives]
    marginals = [Fraction(sum(mask >> v & 1 for mask in residual_coverages),
                          len(alternatives)) for v in vertices(residual)]
    assert set(marginals) == {Fraction(r + 1, 2 * r + 1)}
    print(f"r={r}: n={n}; trapped coverage={original_weight}/{sum(weights)}; "
          f"every residual move loses 1; optimum={sum(weights)}; "
          f"checked lift identities={checked}")


def main():
    assert induced_quasi_kernels(Digraph(()), 0) == [0]
    for r in range(1, 5):
        check(r)
    print("PASS: exact complete-Q enumeration, residual lifts, gain/loss, and strict traps")


if __name__ == "__main__":
    main()
