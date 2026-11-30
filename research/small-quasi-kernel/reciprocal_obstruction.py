#!/usr/bin/env python3
"""Check the specific Paley67 certificate used in RECIPROCAL-COVER.md."""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def closed(out, selected):
    result = selected
    for vertex in vertices(selected):
        result |= out[vertex]
    return result


def quasi_kernel(out, selected):
    if any(out[vertex] & selected for vertex in vertices(selected)):
        return False
    return closed(out, closed(out, selected)) == (1 << len(out)) - 1


def paley67():
    prime = 67
    residues = {x * x % prime for x in range(1, prime)}
    out = [sum(1 << y for y in range(prime) if (y - x) % prime in residues)
           for x in range(prime)]
    assert len(residues) == 33
    assert residues.isdisjoint({-x % prime for x in residues})
    assert all(row.bit_count() == 33 for row in out)
    assert all(quasi_kernel(out, 1 << x) for x in range(prime))

    incoming = [sum(1 << x for x in range(prime) if out[x] & (1 << y))
                for y in range(prime)]
    common = incoming[0] & incoming[1]
    assert list(vertices(common)) == [3, 8, 12, 13, 28, 31, 32, 42,
                                      43, 44, 45, 46, 51, 52, 53, 58]
    histogram = Counter()
    # An affine square automorphism sends any chosen arc to 0 -> 1.
    for c, d in combinations(range(2, prime), 2):
        witnesses = common & incoming[c] & incoming[d]
        assert witnesses, (c, d)
        histogram[witnesses.bit_count()] += 1
    assert histogram == {1: 60, 2: 300, 3: 596, 4: 726, 5: 306, 6: 86, 7: 6}
    assert sum(histogram.values()) == 2080
    dominating = (0, 1, 2, 3, 20)
    assert closed(out, sum(1 << x for x in dominating)) == (1 << prime) - 1
    print("Paley67: every normalized quadruple has a common predecessor.")
    print("2080 witness-count histogram:", dict(sorted(histogram.items())))
    print("Domination number is 5; dominating set:", dominating)
    return out


def check_bridge(tournament):
    size = len(tournament)
    # The triangle is a=0, b=1, c=2; the chosen tournament arc is t=3 -> s=4.
    out = [1 << 1, 1 << 2, 1 << 0] + [row << 3 for row in tournament]
    out[0] |= 1 << 4
    out[3] |= 1 << 0
    full = (1 << len(out)) - 1
    assert all(not (out[v] & (1 << u))
               for u, row in enumerate(out) for v in vertices(row))
    for vertex in range(len(out)):
        reachable = 1 << vertex
        while (next_reachable := closed(out, reachable)) != reachable:
            reachable = next_reachable
        assert reachable == full
        assert not quasi_kernel(out, 1 << vertex)
    assert not quasi_kernel(out, 0)

    pairs = []
    core = 0b111
    for x in range(3):
        for w in range(3, size + 3):
            pair = (1 << x) | (1 << w)
            assert quasi_kernel(out, pair) == ((x, w) not in {(0, 3), (0, 4)})
            if (x, w) not in {(0, 3), (0, 4)}:
                pairs.append(pair)
                coverage = closed(out, pair)
                expected_t = closed(tournament, 1 << (w - 3))
                if x == 0:
                    expected_t |= 1 << 1
                assert coverage >> 3 == expected_t
                assert (coverage & core == core) == ((x, w) == (1, 3))
    # Each part is a tournament, so the checked empty set, singletons, and
    # cross-part pairs exhaust every possible independent set.
    assert len(pairs) == 3 * size - 2
    counts = [sum(bool(closed(out, pair) & (1 << v)) for pair in pairs)
              for v in range(len(out))]
    assert counts[:3] == [2 * size - 1, 2 * size - 2, 2 * size]
    assert counts[4] == 2 * size - 1
    assert min(counts) == (3 * size - 1) // 2
    minimum = Fraction(min(counts), len(pairs))
    assert minimum == Fraction(100, 199)
    print("Bridge digraph: 70 vertices; oriented; strongly connected; 199 complete quasi-kernels.")
    print("Only {b,t} covers the whole triangle; R fails by the bridge lemma.")
    print("Uniform complete-quasi-kernel coverage minimum:", minimum)


if __name__ == "__main__":
    check_bridge(paley67())
