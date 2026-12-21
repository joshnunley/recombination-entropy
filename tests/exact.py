"""Diagnostics independent of the selection formula wherever possible."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from profiles import SQUARE, candidates, continuous, discrete, generations, _exact, _isolate


def check(b, label):
    if not b:
        raise ValueError(label)


def must_reject(f):
    try:
        f()
    except ValueError:
        return
    raise ValueError("invalid input accepted")


def groups(p, s):
    d = defaultdict(list)
    for i in s:
        d[p[i]].append(i)
    return tuple(tuple(b) for b in d.values())


def split(history, law):
    answer = defaultdict(Q)
    for blocks, mass in history.items():
        for choices in product(law, repeat=len(blocks)):
            new = tuple(sorted(b for s, p in zip(blocks, choices) for b in groups(p, s)))
            answer[new] += mass * prod(law[p] for p in choices)
    check(sum(answer.values()) == 1, "mass lost")
    return answer


def direct(history, s):
    occupied = sum(w*sum(not set(b).isdisjoint(s) for b in blocks)
                   for blocks, w in history.items())
    return (len(s)-occupied)/(len(s)-1)


def histories(law, stop):
    n = len(next(iter(law)))
    rows = candidates(law)
    sets = [s for k in range(2, n+1) for s in combinations(range(n), k)]
    check(sets == list(rows), "all subsets in order")
    history = {(tuple(range(n)),): Q(1)}
    for m in range(stop+1):
        values = {s: direct(history, s) for s in sets}
        best = max(values.values())
        check((best, tuple(s for s in sets if values[s] == best)) == discrete(law, m),
              "maximizers by independent history")
        for s, row in rows.items():
            check(sum(c*b**m for b, c in row.items()) == values[s], "candidate by history")
        if m != stop:
            history = split(history, law)
    return (stop+1)*len(rows)


def differential(law):
    # Verify the first-ring ODE on each subset, coefficient by coefficient.
    # Given P, the expected repeated uses add over its blocks.
    rows = candidates(law)
    bases = set().union(*(r.keys() for r in rows.values()))
    for s, row in rows.items():
        check(sum(row.values()) == 1, "initial condition")
        for b in bases:
            after = sum(w*(len(a)-1)*rows[a].get(b, 0) for p, w in law.items()
                        for a in groups(p, s) if len(a) > 1)
            here = (len(s)-1)*row.get(b, Q(0))
            check((b-1)*here == after-here, "wrong ODE")
    return len(rows)*len(bases)


def examples():
    all4 = (0, 1, 2, 3)
    pairs = ((0, 1), (2, 3))
    early = generations(SQUARE)
    check(len(early) == 3 and early[1:] == ((Q(2, 3), (all4,)), (Q(9, 25), pairs)),
          "square in generations")
    check(discrete(SQUARE, 100) == (Q(3, 5)**100, pairs), "tail comparison")
    m, p, cells, ties, at0 = continuous(SQUARE)
    check(m == 5 and len(at0) == 11, "continuous time scale")
    check([w for _, w in cells] == [pairs, (all4,)], "open intervals")
    check(ties == [((Q(1, 2), Q(3, 4)), (*pairs, all4))], "isolated root")
    _exact(p, (Q(-1), Q(1), Q(1)))
    check(len(_isolate((Q(1, 6), Q(-5, 6), Q(1)))) == 2, "interior rational roots")
    check(discrete(SQUARE, 2)[0] != discrete(SQUARE, 1)[0]**2, "naive powering")
    check(discrete(SQUARE, 1)[0] > Q(3, 5), "pair-only rule")
    for law in [{all4: 1}, {(0, 0, 0, 0): 1}, {(9, 9, 7, 7): 1, all4: 0}]:
        check(not continuous(law)[3], "unexpected root")
    print("Square and degenerate profiles passed. Unique switch at y^2 + y - 1 = 0.")


def main():
    equal = {p: Q(1, 8) for p in product(range(2), repeat=3)}
    laws = [SQUARE, {(7, 7, 0, 8): Q(1, 3), (1, 1, 2, 2): Q(2, 3)}, equal,
            {(0, 0, 0, 0): Q(1, 7), (0, 1, 1, 1): Q(4, 7), (1, 2, 2, 0): Q(2, 7)},
            {(1, 1, 1): 1}, {(0, 1, 2): 1}, {(0, 0): Q(1, 2), (0, 1): Q(1, 2)}]
    print(sum(histories(l, 4) for l in laws), "exact subset comparisons by ancestral splitting")
    print(sum(differential(l) for l in laws), "exact first-ring ODE coefficient comparisons")
    # Separate occupancy calculation using all leaf choices.
    for m in range(1, 4):
        leaves = 2**m
        score = Q(3 - sum(Q(len(set(v)), leaves**3) for v in product(range(leaves), repeat=3)), 2)
        check(discrete(equal, m)[0] == score, "enumerated leaves")
    examples()
    bad = [{}, {(0,): 1}, {(0, 0): 1.0}, {(0, 0): 2}, {(0, 0): 2, (0, 1): -1},
           {(0, 0): 1, (0, 1, 2): 0}, {("a", 0): 1}, {(0, 0): True}]
    for law in bad:
        must_reject(lambda: candidates(law))
    for n in [-1, 1.0, True]:
        must_reject(lambda: discrete(SQUARE, n))
    print("Rejected 11 malformed laws or generations.")
    print("Exact diagnostics passed.")


if __name__ == "__main__":
    main()
