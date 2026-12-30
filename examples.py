"""Construct witnesses from the finite bound. Uses only the standard library."""
from itertools import combinations, islice
from math import comb, isqrt, prod


def primes(h):
    sieve = bytearray([1]) * (h + 1)
    for p in range(2, isqrt(h) + 1):
        if sieve[p]:
            for i in range(p * p, h + 1, p):
                sieve[i] = 0
    return [i for i in range(h, 1, -1) if sieve[i]]


def witness(n, e, r, h, holes):
    """holes is a range or set of at most e forbidden entries."""
    pp = primes(h)
    assert r >= 1 and len(holes) <= e < comb(len(pp), r)
    bound = 2 * e + 4 * r + 3
    assert h**r <= n and h * bound <= n
    attempts = 0
    for factors in combinations(pp, r):
        attempts += 1
        a = prod(factors)
        if a not in holes:
            break
    assert a not in holes and attempts <= e + 1

    first = 1
    if isinstance(holes, range) and holes.start == holes.step == 1:
        first = holes.stop
    u, v = [], [a]
    used = {a}
    for p in factors:
        for m in range(first, bound + 1):
            if m in holes or p*m in holes or m in used or p*m in used:
                continue
            u.append(p*m)
            v.append(m)
            used.update((m, p*m))
            break
        else:
            raise AssertionError("No fresh pair")
    assert len(u) == r and len(v) == r + 1 and len(set(u + v)) == 2*r + 1
    assert all(1 <= x <= n and x not in holes for x in u + v)
    assert prod(u) == prod(v)
    return attempts, u, v


def run():
    # In the terminal interval case the lower bound also applies.
    cases = [(10**9, 50000, 2, 8192), (10**18, 10**12, 3, 499999)]
    for n, e, r, h in cases:
        assert n**(r-1) <= e**r
        print("Terminal", n, e, witness(n, e, r, h, range(1, e+1)))

    # Try to block every early choice of product and separately attack the pairs.
    n, e, r, h = cases[0]
    pp = primes(h)
    omit = set(map(prod, islice(combinations(pp, r), e)))
    assert len(omit) == e
    ans = witness(n, e, r, h, omit)
    assert ans[0] == e + 1
    print("Products", ans)
    omit = set(range(1, e//2+1)) | {pp[0]*m for m in range(e//2+1, e+1)}
    ans = witness(n, e, r, h, omit)
    assert ans[2][1] == e + 1
    print("Pairs", ans)

    # All deletion patterns with up to two holes, with the hypotheses checked.
    tested = 0
    for n, e, r, h in [(55, 2, 1, 5), (75, 2, 2, 5), (343, 2, 3, 7)]:
        for j in range(e+1):
            for s in combinations(range(1, n+1), j):
                witness(n, e, r, h, set(s))
                tested += 1
    print("Exhaustive cases", tested)


if __name__ == "__main__":
    run()
