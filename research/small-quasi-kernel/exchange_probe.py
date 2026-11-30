#!/usr/bin/env python3
"""Exact finite diagnostics for global quasi-kernel exchange proposals."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import combinations
import json
import random


def vertices(mask: int):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@dataclass(frozen=True)
class Digraph:
    out: tuple[int, ...]

    def __post_init__(self):
        if any(mask < 0 or mask >> len(self.out) or mask & (1 << v)
               for v, mask in enumerate(self.out)):
            raise ValueError("Expected a loopless finite digraph")

    @property
    def full(self):
        return (1 << len(self.out)) - 1

    def union(self, masks, subset):
        answer = 0
        for v in vertices(subset):
            answer |= masks[v]
        return answer

    @property
    def incoming(self):
        return tuple(sum(1 << u for u, mask in enumerate(self.out) if mask >> v & 1)
                     for v in range(len(self.out)))

    @property
    def reach(self):
        return tuple((1 << v) | mask | self.union(self.out, mask)
                     for v, mask in enumerate(self.out))

    @property
    def comparable(self):
        closure = list(self.out)
        for middle in range(len(self.out)):
            for source in range(len(self.out)):
                if closure[source] >> middle & 1:
                    closure[source] |= closure[middle]
        return tuple(closure[v] | sum(1 << u for u in range(len(self.out))
                                      if closure[u] >> v & 1)
                     for v in range(len(self.out)))

    def independent(self, subset):
        return not subset & self.union(self.out, subset)

    def quasi_kernel(self, subset):
        return self.independent(subset) and self.union(self.reach, subset) == self.full

    def coverage(self, subset):
        return subset | self.union(self.out, subset)

    def minimum_quasi_kernels(self):
        for size in range(len(self.out) + 1):
            result = []
            for chosen in combinations(range(len(self.out)), size):
                subset = sum(1 << v for v in chosen)
                if self.quasi_kernel(subset):
                    result.append(subset)
            if result:
                return result
        raise AssertionError("No quasi-kernel")

    def quasi_kernels(self):
        return [subset for subset in range(self.full + 1) if self.quasi_kernel(subset)]

    def hall_deficiency(self, subset, relation):
        test = subset
        while test:
            neighbors = self.union(relation, test) & ~subset
            if neighbors.bit_count() < test.bit_count():
                return test, neighbors
            test = (test - 1) & subset
        return None

    def private_external(self, subset, vertex):
        return self.reach[vertex] & ~self.union(self.reach, subset ^ (1 << vertex)) & ~subset

    def describe(self):
        return {"n": len(self.out), "out": list(self.out),
                "arcs": [[u, v] for u, mask in enumerate(self.out) for v in vertices(mask)]}


def sink_extension(core, multiplicities):
    if len(multiplicities) != len(core.out) or any(m < 0 for m in multiplicities):
        raise ValueError("Expected one nonnegative sink multiplicity per core vertex")
    out = list(core.out) + [0] * sum(multiplicities)
    groups = []
    next_leaf = len(core.out)
    for parent, count in enumerate(multiplicities):
        group = ((1 << count) - 1) << next_leaf
        groups.append(group)
        out[parent] |= group
        next_leaf += count
    return Digraph(tuple(out)), tuple(groups)


def reference_quasi_kernel(graph, subset):
    selected = set(vertices(subset))
    arcs = {(u, v) for u, mask in enumerate(graph.out) for v in vertices(mask)}
    if any(u in selected and v in selected for u, v in arcs):
        return False
    one_step = {v for u, v in arcs if u in selected}
    two_step = {v for u, v in arcs if u in one_step}
    return selected | one_step | two_step == set(range(len(graph.out)))


def adjacency_exchange_relation(graph, quasi_kernels, chosen, slack=0):
    relation = [a | b for a, b in zip(graph.out, graph.incoming)]
    for replacement in quasi_kernels:
        if replacement.bit_count() <= chosen.bit_count() + slack:
            for removed in vertices(chosen & ~replacement):
                relation[removed] |= replacement & ~chosen
    return tuple(relation)


def verify():
    empty = Digraph(())
    assert empty.quasi_kernels() == [0]
    triangle = Digraph((2, 4, 1))
    fixtures = 0
    for sizes in ((0, 0, 0), (1, 1, 1), (2, 2, 2), (3, 3, 3),
                  (3, 3, 2), (1, 2, 3)):
        graph, groups = sink_extension(triangle, sizes)
        all_q = graph.quasi_kernels()
        assert all_q == [q for q in range(graph.full + 1)
                         if reference_quasi_kernel(graph, q)]
        assert all(graph.incoming)
        expected_size = 1 + min(sizes)
        expected_minima = {(1 << i) | groups[(i - 1) % 3]
                           for i in range(3) if sizes[(i - 1) % 3] == min(sizes)}
        minimum = graph.minimum_quasi_kernels()
        assert set(minimum) == expected_minima
        assert all(q.bit_count() == expected_size for q in minimum)
        for q in all_q:
            core_part = q & triangle.full
            assert core_part.bit_count() == 1
            core_vertex = next(vertices(core_part))
            assert groups[(core_vertex - 1) % 3] & ~q == 0
        if sizes == (1, 1, 1):
            assert all(graph.coverage(q).bit_count() == 4 for q in minimum)
            assert all(graph.hall_deficiency(q, graph.incoming) for q in minimum)
            assert all(any(not graph.private_external(q, v) for v in vertices(q))
                       for q in minimum)
        if sizes == (2, 2, 2):
            adjacency = tuple(a | b for a, b in zip(graph.out, graph.incoming))
            assert all(graph.coverage(q).bit_count() == 6 for q in minimum)
            assert all(graph.hall_deficiency(q, adjacency) for q in minimum)
        if sizes == (3, 3, 3):
            assert all(graph.hall_deficiency(q, graph.comparable) for q in minimum)
        if sizes == (3, 3, 2):
            q, = minimum
            assert q == 1537
            assert min(p.bit_count() for p in all_q if groups[2] & ~p) == 4
            relation = adjacency_exchange_relation(graph, all_q, q)
            assert graph.union(relation, groups[2]) & ~q == 4
            assert graph.hall_deficiency(q, relation)
        fixtures += 1
        print(json.dumps({"verified_sink_sizes": sizes, "n": len(graph.out),
                          "minimum_Q": [list(vertices(q)) for q in minimum]}))

    core = Digraph((6, 8, 1, 0))
    assert core.minimum_quasi_kernels() == [1]
    graph, groups = sink_extension(core, (0, 0, 0, 2))
    costs = {q: q.bit_count() + sum(groups[v].bit_count() for v in range(4)
                                  if not core.coverage(q) >> v & 1)
             for q in core.quasi_kernels()}
    assert min(costs.values()) == graph.minimum_quasi_kernels()[0].bit_count() == 2
    assert costs[1] == 3
    assert all(reference_quasi_kernel(graph, q) == graph.quasi_kernel(q)
               for q in range(graph.full + 1))
    print(json.dumps({"verified_penalty_example": True,
                      "core_minimum_Q": [[0]], "extension_minimum_size": 2}))
    print(f"PASS: empty graph, {fixtures} sink-family fixtures, and weighted-penalty fixture")


def failures(graph):
    minimum = graph.minimum_quasi_kernels()
    best_coverage = max(graph.coverage(q).bit_count() for q in minimum)
    best = [q for q in minimum if graph.coverage(q).bit_count() == best_coverage]
    incoming = graph.incoming
    relations = {"incoming": incoming,
                 "outgoing": graph.out,
                 "adjacency": tuple(a | b for a, b in zip(graph.out, incoming)),
                 "two_step_out": graph.reach}
    answer = {}
    for selection, choices in (("minimum", minimum), ("minmax", best)):
        for name, relation in relations.items():
            bad = [(q, graph.hall_deficiency(q, relation)) for q in choices]
            bad = [(q, fail) for q, fail in bad if fail]
            if bad:
                q, (subset, neighbors) = bad[0]
                data = {"Q": list(vertices(q)), "S": list(vertices(subset)),
                        "neighbors": list(vertices(neighbors)),
                        "minimum_Q": [list(vertices(q)) for q in minimum],
                        "minmax_Q": [list(vertices(q)) for q in best]}
                answer[f"{selection}/{name}/some_fail"] = data
                if len(bad) == len(choices):
                    answer[f"{selection}/{name}/all_fail"] = data
        bad = [(q, [v for v in vertices(q) if not graph.private_external(q, v)])
               for q in choices]
        bad = [(q, missing) for q, missing in bad if missing]
        if bad:
            q, missing = bad[0]
            data = {"Q": list(vertices(q)), "no_private_external": missing,
                    "minimum_Q": [list(vertices(q)) for q in minimum],
                    "minmax_Q": [list(vertices(q)) for q in best]}
            answer[f"{selection}/private_external/some_fail"] = data
            if len(bad) == len(choices):
                answer[f"{selection}/private_external/all_fail"] = data
    return answer


def exhaustive(n):
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
    for mask in range(1 << len(arcs)):
        out = [0] * n
        for index in vertices(mask):
            u, v = arcs[index]
            out[u] |= 1 << v
        graph = Digraph(tuple(out))
        if all(graph.incoming):
            yield graph


def random_graph(n, rng, trial):
    out = [0] * n
    denominator = 2 + trial % 7
    if trial % 2:
        for u in range(n):
            for v in range(u):
                choice = rng.randrange(denominator)
                if choice == 0:
                    out[u] |= 1 << v
                elif choice == 1:
                    out[v] |= 1 << u
    else:
        for u in range(n):
            for v in range(n):
                if u != v and rng.randrange(denominator) == 0:
                    out[u] |= 1 << v
    incoming = Digraph(tuple(out)).incoming
    for v, mask in enumerate(incoming):
        if not mask:
            u = rng.randrange(n - 1)
            u += u >= v
            out[u] |= 1 << v
    return Digraph(tuple(out))


def search(args):
    rng = random.Random(args.seed)
    found = set()
    counts = {}
    for n in range(2, args.max_n + 1):
        graphs = exhaustive(n) if n <= args.exhaustive_n else (
            random_graph(n, rng, trial) for trial in range(args.samples))
        count = 0
        for graph in graphs:
            count += 1
            for label, data in failures(graph).items():
                if label not in found:
                    found.add(label)
                    print(json.dumps({"label": label, **graph.describe(), **data}), flush=True)
        counts[n] = count
        print(json.dumps({"completed_n": n, "graphs": count}), flush=True)
    print(json.dumps({"counts": counts, "failed_properties": sorted(found), "seed": args.seed}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true",
                        help="run bounded deterministic searches instead of checking fixtures")
    parser.add_argument("--max-n", type=int, default=10)
    parser.add_argument("--exhaustive-n", type=int, default=4)
    parser.add_argument("--samples", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=20261130)
    args = parser.parse_args()
    if args.search:
        search(args)
    else:
        verify()


if __name__ == "__main__":
    main()
