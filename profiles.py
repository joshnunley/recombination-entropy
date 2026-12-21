"""Exact coefficient and all maximizing subsets. Standard library only.

A partition is a tuple of integer labels, one per site. A law maps
partitions to rational weights. Intended for small examples.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm


def subsets(items):
    items = tuple(items)
    for k in range(2, len(items)+1):
        yield from combinations(items, k)


def _clean(d):
    return {b: x for b, x in d.items() if x}


def _diff(a, b):
    return _clean({k: a.get(k, Q(0))-b.get(k, Q(0)) for k in a.keys() | b.keys()})


def candidates(law):
    """Map each subset to the grouped coefficients of b^m or exp((b-1)t)."""
    if not isinstance(law, dict) or not law:
        raise ValueError("Supply a nonempty dictionary.")
    first = next(iter(law))
    if not isinstance(first, tuple) or len(first) < 2:
        raise ValueError("At least two sites required.")
    for p, w in law.items():
        if (not isinstance(p, tuple) or len(p) != len(first) or
                any(type(i) is not int for i in p)):
            raise ValueError("Expected equal-length tuples of integer labels.")
        if type(w) not in (int, Q) or w < 0:
            raise ValueError("Use nonnegative exact weights.")
    if sum(law.values()) != 1:
        raise ValueError("Weights must sum to one.")
    chance, rows = {}, {}
    for s in subsets(range(len(first))):
        chance[s] = sum((w for p, w in law.items()
                         if all(p[i] == p[s[0]] for i in s)), Q(0))
        row = {}
        for a in subsets(s):
            b = chance[a]
            row[b] = row.get(b, Q(0)) + Q((-1)**len(a), len(s)-1)
        rows[s] = _clean(row)
    return rows


def _winners(xs, compare):
    best = []
    for x in xs:
        d = compare(x, best[0]) if best else 1
        if d > 0:
            best = [x]
        elif not d:
            best.append(x)
    return tuple(best)


def _evaluate(rows, m):
    scores = {s: sum((x*b**m for b, x in row.items()), Q(0)) for s, row in rows.items()}
    best = _winners(rows, lambda i, j: scores[i]-scores[j])
    return scores[best[0]], best


def discrete(law, m):
    if type(m) is not int or m < 0:
        raise ValueError("Generation must be a nonnegative integer.")
    return _evaluate(candidates(law), m)


def generations(law):
    """Return scores and winners from 0 through a certified stable generation.

    Later scores can still vary. All later winner sets match the last one.
    """
    rows = candidates(law)
    stop = 1
    for a, b in combinations(rows.values(), 2):
        diff = _diff(a, b)
        diff.pop(0, None)
        if diff:
            lead = max(diff)
            top = abs(diff.pop(lead))
            while top <= sum(abs(c)*(x/lead)**stop for x, c in diff.items()):
                stop += 1
    return tuple(_evaluate(rows, m) for m in range(stop+1))


# Polynomials over Q in increasing order of degree. Zero is ().
def _trim(p):
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def _mul(p, q):
    a = [Q(0)] * (len(p)+len(q))
    for i, c in enumerate(p):
        for j, d in enumerate(q):
            a[i+j] += c*d
    return _trim(a)


def _div(p, q):
    if not q:
        raise ZeroDivisionError("zero polynomial")
    r = list(p)
    a = [Q(0)] * max(len(p)-len(q)+1, 0)
    while len(r) >= len(q):
        k = len(r)-len(q)
        a[k] = r[-1]/q[-1]
        for j, d in enumerate(q):
            r[j+k] -= a[k]*d
        _trim(r)
    return _trim(a), tuple(r)


def _exact(p, q):
    a, r = _div(p, q)
    if r:
        raise ArithmeticError("inexact polynomial division")
    return a


def _monic(p):
    return tuple(c/p[-1] for c in p)


def _gcd(p, q):
    while q:
        p, q = q, _div(p, q)[1]
    return _monic(p)


def _deriv(p):
    return tuple(k*p[k] for k in range(1, len(p)))


def _at(p, x):
    a = Q(0)
    for c in reversed(p):
        a = c + x*a
    return a


def _sturm(p):
    chain = [p, _deriv(p)]
    while chain[-1]:
        rem = _div(chain[-2], chain[-1])[1]
        chain.append(tuple(-c for c in rem))
    return chain[:-1]


def _variation(chain, x):
    nz = [a for p in chain if (a := _at(p, x))]
    return sum(a*b < 0 for a, b in zip(nz, nz[1:]))


def _isolate(p):
    """Isolate interior roots with rational endpoints avoiding all roots."""
    chain = _sturm(p)
    at = lambda x: _variation(chain, x)
    work = [(Q(0), Q(1))]
    ans = []
    while work:
        a, b = work.pop()
        count = at(a)-at(b)
        if count == 1 and a > 0 and b < 1:
            ans.append((a, b))
        elif count:
            t = (a+b)/2
            while not _at(p, t):
                t = (a+t)/2
            work.extend([(t, b), (a, t)])
    return ans


def _polynomial(row, denominator):
    p = [Q(0)]*(denominator+1)
    for x, c in row.items():
        p[int(denominator*(1-x))] = c
    return _trim(p)


def continuous(law):
    """All ties and open-interval winners, in increasing y=exp(-t/M).

    Return M, a monic polynomial P, a list of open-cell samples and
    winners, a list of isolators and winners at interior roots of P,
    then winners at t=0. Consecutive cells may share winners.
    """
    rows = candidates(law)
    m = lcm(*(b.denominator for r in rows.values() for b in r))
    pair, p = {}, (Q(1),)
    for i, j in combinations(rows, 2):
        q = _polynomial(_diff(rows[i], rows[j]), m)
        pair[i, j] = q
        pair[j, i] = tuple(-c for c in q)
        if not q:
            continue
        # Square-free union of roots. Drop 0 and 1 before counting.
        q = _monic(_exact(q, _gcd(q, _deriv(q))))
        for a in (Q(0), Q(1)):
            if not _at(q, a):
                q = _exact(q, (-a, Q(1)))
        p = _mul(p, _exact(q, _gcd(p, q)))
    roots = _isolate(p)
    cells, ties = [], []
    left = Q(0)
    for a, b in roots:
        sample = (left+a)/2
        cells.append((sample, _winners(rows, lambda i, j: _at(pair[i, j], sample))))

        def at_root(i, j):
            q = pair[i, j]
            if not q:
                return Q(0)
            common = _sturm(_gcd(q, p))
            if _variation(common, a) != _variation(common, b):
                return Q(0)
            return _at(q, a)

        ties.append(((a, b), _winners(rows, at_root)))
        left = b
    sample = (left+1)/2
    cells.append((sample, _winners(rows, lambda i, j: _at(pair[i, j], sample))))
    return m, p, cells, ties, _evaluate(rows, 0)[1]


SQUARE = {(0, 0, 1, 1): Q(3, 5), (0, 1, 0, 1): Q(2, 5)}

if __name__ == "__main__":
    print("Discrete, from generation zero through certified stabilization")
    for k, item in enumerate(generations(SQUARE)):
        print(k, item)
    print("Continuous, in increasing y")
    print(continuous(SQUARE))
