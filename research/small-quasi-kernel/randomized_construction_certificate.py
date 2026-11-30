#!/usr/bin/env python3
"""Exact CL-family certificates; no random search or conjecture verification."""
from functools import lru_cache


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def union(out, selected):
    result = selected
    for v in bits(selected):
        result |= out[v]
    return result


def independent(out, selected):
    return all(not (out[v] & selected) for v in bits(selected))


def complete(out, selected):
    return independent(out, selected) and union(out, union(out, selected)) == (1 << len(out)) - 1


def outputs(out, preprocess=False):
    @lru_cache(None)
    def recurse(remaining):
        if not remaining:
            return frozenset({0})
        incoming = 0
        for v in bits(remaining):
            incoming |= out[v]
        sources = remaining & ~incoming
        if preprocess and sources:
            rest = remaining & ~union(out, sources)
            return frozenset(q | sources for q in recurse(rest))
        result = set()
        for v in bits(remaining):
            rest = remaining & ~((1 << v) | out[v])
            for q in recurse(rest):
                result.add(q if any(out[u] >> v & 1 for u in bits(q)) else q | (1 << v))
        return frozenset(result)
    return recurse((1 << len(out)) - 1)


def dag_kernel(out, selected):
    remaining, kernel = selected, 0
    while remaining:
        incoming = 0
        for v in bits(remaining):
            incoming |= out[v]
        sources = remaining & ~incoming
        if not sources:
            return None
        # Test acyclicity separately; kernel deletion could conceal a cycle.
        remaining &= ~sources
    remaining = selected
    while remaining:
        incoming = 0
        for v in bits(remaining):
            incoming |= out[v]
        sources = remaining & ~incoming
        kernel |= sources
        remaining &= ~union(out, sources)
    return kernel


def fixture(r):
    n = 2 * r + 1
    q, t, z = n, n + 1, n + 2
    out = [sum(1 << ((v + d) % n) for d in range(1, r + 1)) | (1 << t)
           for v in range(n)]
    out += [((1 << n) - 1) | (1 << t), (1 << q) | (1 << z), 1 << q]
    return tuple(out), q, t, z


def main():
    for r in (1, 2, 3):
        out, q, t, z = fixture(r)
        full = (1 << len(out)) - 1
        weighted = (1 << q) - 1
        for v in range(len(out)):
            reach = 1 << v
            while union(out, reach) != reach:
                reach = union(out, reach)
            assert reach == full
        assert complete(out, 1 << q)
        all_q = {s for s in range(full + 1) if complete(out, s)}
        assert {s for s in all_q if (union(out, s) & weighted).bit_count() == q} == {1 << q}
        unrestricted = outputs(out)
        aware = outputs(out, True)
        assert aware <= unrestricted <= all_q
        for family in (unrestricted, aware):
            assert all(not (s >> q & 1) for s in family)
            assert max((union(out, s) & weighted).bit_count() for s in family) == r + 1
        certificates = set()
        for p in range(full + 1):
            if union(out, p) != full:
                continue
            kernel = dag_kernel(out, p)
            if kernel is not None:
                certificates.add(kernel)
        assert certificates == unrestricted
        print(f'r={r}: {len(out)} vertices, CL={len(unrestricted)}, source-aware={len(aware)}; '
              f'best coverage {r+1}/{q}, unique unrestricted QK optimum is forbidden q')
    path = (2, 4, 0)
    assert outputs(path) == {1, 5}
    assert outputs(path, True) == {5}
    print('PASS: full CL/certificate equality on fixtures; source preprocessing is a strict subfamily')


if __name__ == '__main__':
    main()
