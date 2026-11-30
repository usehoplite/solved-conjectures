#!/usr/bin/env python3
"""Exact Paley7 certificate for the designated-set dual barrier."""

from fractions import Fraction
from itertools import combinations


def members(mask):
    return [v for v in range(7) if mask & (1 << v)]


def main():
    out = [{(v + d) % 7 for d in (1, 2, 4)} for v in range(7)]
    assert all((v in out[u]) != (u in out[v]) for u, v in combinations(range(7), 2))
    assert all(len(out[v] & out[u]) == 1 for v in range(7) for u in out[v])

    def kernel(mask):
        if not mask:
            return True
        selected = set(members(mask))
        return any(selected <= {v} | out[v] for v in selected)

    def perfect(mask):
        subset = mask
        while subset:
            if not kernel(subset):
                return False
            subset = (subset - 1) & mask
        return True

    def acyclic(mask):
        remaining = set(members(mask))
        while remaining:
            sources = [v for v in remaining
                       if not any(v in out[u] for u in remaining)]
            if not sources:
                return False
            remaining.remove(sources[0])
        return True

    designated = [mask for mask in range(128) if perfect(mask)]
    assert all(perfect(mask) == acyclic(mask) for mask in range(128))
    assert max(mask.bit_count() for mask in designated) == 3
    assert perfect(sum(1 << v for v in (0, 1, 2)))
    rooted_k = [max(mask.bit_count() - 1 for mask in designated if mask & (1 << v))
                for v in range(7)]
    assert rooted_k == [2] * 7

    covers = [{v} | out[v] for v in range(7)]
    assert all(set.union(cover, *(out[u] for u in cover)) == set(range(7))
               for cover in covers)
    rooted_m = [max(len(cover) - 1 for cover in covers if v in cover)
                for v in range(7)]
    assert rooted_m == [3] * 7
    assert all(u in covers[v] or v in covers[u] for u, v in combinations(range(7), 2))
    print("Paley7: all 128 designated subsets checked by kernel and acyclicity definitions.")
    print("Rooted designated-set maxima:", rooted_k, "sum=14 < 21 support edges.")
    print("Actual rooted quasi-kernel maxima:", rooted_m, "sum=21 = 21 support edges.")
    print("For lexicographic power k, proof gives n=7^k, largest perfect set=3^k.")
    for k in (1, 2, 3):
        n, capacity = 7**k, 3**k - 1
        ratio = Fraction(2 * capacity, n - 1)
        assert ratio < 1
        print(f"Formula only, not graph enumeration: k={k}, n={n}, ratio={ratio}")


if __name__ == "__main__":
    main()
