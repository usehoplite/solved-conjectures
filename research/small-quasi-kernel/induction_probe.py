#!/usr/bin/env python3
"""Exact diagnostics for STRUCTURAL-INDUCTION.md; not a universal proof."""

from dataclasses import dataclass
from itertools import product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


@dataclass(frozen=True)
class Digraph:
    out: tuple[int, ...]

    @property
    def n(self):
        return len(self.out)

    @property
    def full(self):
        return (1 << self.n) - 1

    def neighbours(self, selected, universe=None):
        result = 0
        for vertex in bits(selected):
            result |= self.out[vertex]
        return result & (self.full if universe is None else universe)

    def independent(self, selected):
        return not (selected & self.neighbours(selected))

    def sources(self, universe):
        return universe & ~self.neighbours(universe, universe)

    def reach_two(self, selected, universe):
        first = self.neighbours(selected, universe)
        return (selected | first | self.neighbours(first, universe)) & universe

    def quasi(self, selected, universe=None):
        universe = self.full if universe is None else universe
        return (not selected & ~universe and self.independent(selected)
                and self.reach_two(selected, universe) == universe)

    def quasi_kernels(self, universe):
        return (q for q in subsets(universe) if self.quasi(q, universe))

    def lift(self, seed, residual_q):
        return residual_q | (seed & ~self.neighbours(residual_q))


def from_edges(n, edges):
    out = [0] * n
    for source, target in edges:
        assert source != target
        out[source] |= 1 << target
    return Digraph(tuple(out))


def cycle(n):
    return from_edges(n, ((v, (v + 1) % n) for v in range(n)))


def attach_leaves(core, multiplicities):
    assert len(multiplicities) == core.n
    edges = [(v, w) for v in range(core.n) for w in bits(core.out[v])]
    groups = []
    next_vertex = core.n
    for parent, count in enumerate(multiplicities):
        group = 0
        for _ in range(count):
            edges.append((parent, next_vertex))
            group |= 1 << next_vertex
            next_vertex += 1
        groups.append(group)
    return from_edges(next_vertex, edges), tuple(groups)


def cleanup(graph, seed):
    out_seed = graph.neighbours(seed)
    residual = graph.full & ~(seed | out_seed)
    boundary = graph.sources(residual)
    boundary_out = graph.neighbours(boundary, residual)
    canceled = seed & graph.neighbours(boundary)
    frontier = residual & ~(boundary | boundary_out)
    selected = boundary
    extra_selected = extra_out = discarded = 0
    while graph.sources(frontier):
        sources = graph.sources(frontier)
        isolated = sum(1 << v for v in bits(sources)
                       if not graph.out[v] & frontier)
        frontier &= ~isolated
        discarded += isolated.bit_count()
        sources = graph.sources(frontier)
        if sources:
            vertex = sources & -sources
            outgoing = graph.neighbours(vertex, frontier)
            assert outgoing
            selected |= vertex
            extra_selected += 1
            extra_out += outgoing.bit_count()
            frontier &= ~(vertex | outgoing)
    delta = (seed.bit_count() + boundary.bit_count() - out_seed.bit_count()
             - boundary_out.bit_count() - 2 * canceled.bit_count())
    surplus = extra_out + discarded - extra_selected
    assert surplus >= 0
    assert graph.independent(selected)
    assert not graph.neighbours(selected, frontier)
    assert not graph.neighbours(frontier, selected)
    assert not graph.sources(frontier)
    assert not (residual & ~frontier) & ~graph.reach_two(selected, residual)
    return residual, boundary, frontier, selected, delta, surplus


def check_lift(graph, seed, residual_q):
    out_seed = graph.neighbours(seed)
    residual = graph.full & ~(seed | out_seed)
    assert graph.independent(seed)
    assert graph.quasi(residual_q, residual)
    lifted = graph.lift(seed, residual_q)
    assert graph.quasi(lifted)
    canceled = (seed & graph.neighbours(residual_q)).bit_count()
    defect = 2 * residual_q.bit_count() - residual.bit_count()
    assert (2 * lifted.bit_count() - graph.n
            == defect + seed.bit_count() - out_seed.bit_count() - 2 * canceled)
    return lifted


def check_small_graphs(maximum=4):
    graphs = source_free = lifts = cleanup_lifts = 0
    for n in range(maximum + 1):
        row_choices = [tuple(subsets(((1 << n) - 1) ^ (1 << v)))
                       for v in range(n)]
        for rows in product(*row_choices):
            graph = Digraph(rows)
            graphs += 1
            no_sources = not graph.sources(graph.full)
            source_free += no_sources
            for seed in subsets(graph.full):
                if not graph.independent(seed):
                    continue
                residual = graph.full & ~(seed | graph.neighbours(seed))
                for q in graph.quasi_kernels(residual):
                    check_lift(graph, seed, q)
                    lifts += 1
                if not no_sources or not seed:
                    continue
                _, boundary, frontier, selected, delta, surplus = cleanup(graph, seed)
                initial_canceled = (seed & graph.neighbours(boundary)).bit_count()
                for final_q in graph.quasi_kernels(frontier):
                    residual_q = selected | final_q
                    lifted = check_lift(graph, seed, residual_q)
                    additional_canceled = ((seed & graph.neighbours(residual_q)).bit_count()
                                           - initial_canceled)
                    assert (2 * lifted.bit_count() - n
                            == 2 * final_q.bit_count() - frontier.bit_count()
                            + delta - surplus - 2 * additional_canceled)
                    if (2 * final_q.bit_count() <= frontier.bit_count()
                            and delta <= surplus + frontier.bit_count() % 2):
                        assert 2 * lifted.bit_count() <= n
                    cleanup_lifts += 1
    print(f"All loopless digraphs n<={maximum}: {graphs}; source-free: {source_free}; "
          f"valid lifts: {lifts}; cleanup lifts: {cleanup_lifts}.")


def check_cycles_and_sccs():
    for n in (3, 5, 7, 9):
        graph = cycle(n)
        for seed in subsets(graph.full):
            if seed and graph.independent(seed):
                residual = graph.full & ~(seed | graph.neighbours(seed))
                assert residual and graph.sources(residual)
    triangle = cycle(3)
    assert not triangle.independent((1 << 0) | (1 << 2))
    assert check_lift(triangle, 1 << 0, 1 << 2) == 1 << 2
    for multiplicity in range(2, 7):
        graph, _ = attach_leaves(triangle, (0, 0, multiplicity))
        constrained = min(q.bit_count() for q in graph.quasi_kernels(graph.full) if q & 1)
        optimum = min(q.bit_count() for q in graph.quasi_kernels(graph.full))
        assert constrained == multiplicity + 1
        assert optimum == 1 and graph.quasi(1 << 2)
    for weights in product(range(3), repeat=3):
        graph, groups = attach_leaves(triangle, weights)
        for core_q in triangle.quasi_kernels(triangle.full):
            covered = core_q | triangle.neighbours(core_q)
            extension = core_q
            for v in range(3):
                if not covered & (1 << v):
                    extension |= groups[v]
            assert graph.quasi(extension)
            constrained = min(q.bit_count() for q in graph.quasi_kernels(graph.full)
                              if q & triangle.full == core_q)
            assert constrained == extension.bit_count()
    print("Odd-cycle obstruction, SCC forced-extension obstruction, and pendant-leaf identity passed.")


def paley():
    return from_edges(7, ((v, (v + step) % 7) for v in range(7) for step in (1, 2, 4)))


def paley_independent_seeds(graph, groups):
    leaves = graph.full & ~((1 << 7) - 1)
    for seed in subsets(leaves):
        if seed:
            yield seed
    for v in range(7):
        for chosen_leaves in subsets(leaves & ~groups[v]):
            yield chosen_leaves | (1 << v)


def check_paley_obstruction():
    core = paley()
    for v in range(7):
        remaining_core = core.full & ~((1 << v) | core.out[v])
        assert remaining_core.bit_count() == 3
        assert not core.sources(remaining_core)
        assert all((core.out[u] & remaining_core).bit_count() == 1
                   for u in bits(remaining_core))
        assert core.quasi(1 << v)
    graph, groups = attach_leaves(core, (2,) * 7)
    seeds = lifts = 0
    for seed in paley_independent_seeds(graph, groups):
        assert graph.independent(seed)
        residual, boundary, frontier, _, delta, surplus = cleanup(graph, seed)
        assert delta > surplus + frontier.bit_count() % 2
        assert surplus == 0
        seeds += 1
        core_seed = seed & core.full
        if not core_seed:
            assert delta == seed.bit_count() and not boundary
            continue
        remaining_core = residual & core.full
        leaf_c = seed & graph.neighbours(remaining_core) & ~core.full
        assert delta == 2 + leaf_c.bit_count()
        for u in bits(remaining_core):
            successor = next(bits(core.out[u] & remaining_core))
            predecessor = next(w for w in bits(remaining_core) if core.out[w] & (1 << u))
            residual_q = boundary | (1 << u) | (groups[predecessor] & ~seed)
            lifted = check_lift(graph, seed, residual_q)
            assert lifted.bit_count() == 9 + (seed & groups[successor]).bit_count()
            lifts += 1
    assert seeds == 45055
    graph, groups = attach_leaves(core, (6,) * 7)
    for v in range(7):
        seed = 1 << v
        residual, boundary, _, _, _, _ = cleanup(graph, seed)
        remaining_core = residual & core.full
        for u in bits(remaining_core):
            predecessor = next(w for w in bits(remaining_core) if core.out[w] & (1 << u))
            residual_q = boundary | (1 << u) | groups[predecessor]
            lifted = check_lift(graph, seed, residual_q)
            assert lifted.bit_count() == 25 and 2 * lifted.bit_count() > graph.n
        optimum_witness = seed
        for u in bits(remaining_core):
            optimum_witness |= groups[u]
        assert optimum_witness.bit_count() == 19 and graph.quasi(optimum_witness)
    print(f"Paley7+k=2 leaves: all {seeds} independent seeds fail even parity-aware cleanup budget; "
          f"{lifts} root-conditioned minimum lifts checked.")
    print("Paley7+k=6 leaves: 49 vertices, each tested core-seed lift has size 25; "
          "explicit global quasi-kernels have size 19.")


def check_tight_frontier_identities():
    graphs = extensions = exchanges = 0
    for n in range(1, 5):
        row_choices = [tuple(subsets(((1 << n) - 1) ^ (1 << v)))
                       for v in range(n)]
        for rows in product(*row_choices):
            graph = Digraph(rows)
            kernels = list(graph.quasi_kernels(graph.full))
            minimum = min(q.bit_count() for q in kernels)
            minimum_kernels = [q for q in kernels if q.bit_count() == minimum]
            graphs += 1
            for p in range(n):
                prescribed = [q for q in kernels
                              if (q | graph.neighbours(q)) & (1 << p)]
                assert prescribed
                rho = min(q.bit_count() for q in prescribed)
                weights = tuple(int(v == p) for v in range(n))
                extended, _ = attach_leaves(graph, weights)
                actual = min(q.bit_count() for q in extended.quasi_kernels(extended.full))
                assert actual == min(rho, minimum + 1)
                extensions += 1
                if rho == minimum:
                    continue
                for q in minimum_kernels:
                    for u in bits(graph.neighbours(q)):
                        if not graph.out[u] & (1 << p):
                            continue
                        adjacent = q & graph.out[u]
                        adjacent |= sum(1 << v for v in bits(q) if graph.out[v] & (1 << u))
                        replacement = (q & ~adjacent) | (1 << u)
                        assert adjacent and graph.independent(replacement)
                        assert replacement.bit_count() <= minimum
                        missing = graph.full & ~graph.reach_two(replacement, graph.full)
                        assert missing
                        private = (graph.reach_two(adjacent, graph.full)
                                   & ~graph.reach_two(q & ~adjacent, graph.full))
                        assert not missing & ~private
                        exchanges += 1
    print(f"Single-sink identity: {graphs} digraphs, {extensions} prescribed vertices; "
          f"{exchanges} obstructed minimum-set exchanges checked.")
    print("Tight-frontier itself remains unproved; these checks validate only the stated identities.")


def main():
    check_small_graphs()
    check_cycles_and_sccs()
    check_paley_obstruction()
    print("Exact diagnostic checks passed; no full conjecture proof or counterexample is claimed.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tight-frontier", action="store_true")
    args = parser.parse_args()
    if args.tight_frontier:
        check_tight_frontier_identities()
    else:
        main()
