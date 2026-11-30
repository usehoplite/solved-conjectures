"""Check a finite prefix of the arc-repair obstruction, not the conjecture."""


def family(branches: int, added_arc: bool) -> list[int]:
    out = [0] * (2 * branches + 3)
    out[1] = (1 << 0) | (1 << 2)
    out[2] = (1 << 1) | int(added_arc)
    for i in range(branches):
        x, y = 3 + 2 * i, 4 + 2 * i
        out[0] |= 1 << x
        out[x] = 1 << y
    return out


def minimum_quasi_kernel(out: list[int]) -> int:
    n = len(out)
    all_vertices = (1 << n) - 1
    reach_two = []
    for vertex in range(n):
        reached = (1 << vertex) | out[vertex]
        for middle in range(n):
            if out[vertex] & (1 << middle):
                reached |= out[middle]
        reach_two.append(reached)

    minimum = n + 1
    for candidate in range(1 << n):
        if candidate.bit_count() >= minimum:
            continue
        reached = 0
        for vertex in range(n):
            if candidate & (1 << vertex):
                if out[vertex] & candidate:
                    break
                reached |= reach_two[vertex]
        else:
            if reached == all_vertices:
                minimum = candidate.bit_count()
    return minimum


def main() -> None:
    for branches in range(1, 6):
        before = family(branches, added_arc=False)
        after = family(branches, added_arc=True)
        for vertex in range(len(before)):
            assert not before[vertex] & (1 << vertex)
            assert not after[vertex] & (1 << vertex)
            assert sum(bool(row & (1 << vertex)) for row in before) == 1
            assert any(row & (1 << vertex) for row in after)
        assert sum((a ^ b).bit_count() for a, b in zip(before, after)) == 1
        assert minimum_quasi_kernel(before) == 2
        assert minimum_quasi_kernel(after) == branches + 1
        print(f"m={branches}: minimum 2 -> {branches + 1}, n={len(before)}")


if __name__ == "__main__":
    main()
