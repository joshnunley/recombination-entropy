# Sharp entropy contraction for recombination

Verification companion to Joshua Nunley’s paper. Planned release v1.0.0. The paper is distributed separately.

[Proof map](PROOFS.md) · [Reproduction](VERIFY.md) · [Lean sources](lean/) · [Replay record](evidence/clean.log)

A random partition divides the coordinates among independent copies of a joint sample. Forget the partition. What fraction of the initial total correlation can survive? Over inputs with varying marginals, take each subset S of size at least two and count how many parental samples it uses. Subtract the expected count from the number of sites in S, divide by |S|−1, then take the largest value. This gives the sharp fraction.

[Sharp](lean/Sharp.lean) proves necessity and sufficiency of these tests for all finite input laws. [Quantitative](lean/Quantitative.lean) gives a finite loss when some sites have probabilities bounded away from zero. [Ancestry](lean/Ancestry.lean) proves the discrete tests and [Exponential](lean/Exponential.lean) the exact exponential envelope of the continuous profiles. [FullSet](lean/FullSet.lean) and [Tagged](lean/Tagged.lean) treat allocation to a fixed set of leaves. The [map](PROOFS.md) specifies the inputs, scope and remaining written arguments, including smoothing, limit classification, continuous-time representation, entropy production, probability limits and quantum statements.

## Run the full replay

With Bash, Python 3.10 or later, Git and Lean via elan, run from the repository root.

```sh
python3 -B verify.py
```

The first run can fetch pinned dependencies. [VERIFY.md](VERIFY.md) describes offline use and the lighter records and examples commands.

## The square

[profiles.py](profiles.py) uses exact rational arithmetic for small partition laws. A tuple gives a parent label for each site, with equal labels meaning a common parent. Weights are nonnegative Python integers or fractions summing to one. Zero weights and multiple labelings of a partition are allowed. Sites are numbered from zero.

```python
from fractions import Fraction as Q
from profiles import generations, continuous

square = {(0, 0, 1, 1): Q(3, 5), (0, 1, 0, 1): Q(2, 5)}
early = generations(square)
assert early[1] == (Q(2, 3), ((0, 1, 2, 3),))
assert early[2] == (Q(9, 25), ((0, 1), (2, 3)))

M, polynomial, cells, ties, at_zero = continuous(square)
assert M == 5 and len(at_zero) == 11
assert ties == [((Q(1, 2), Q(3, 4)), ((0, 1), (2, 3), (0, 1, 2, 3)))]
```

The discrete result starts at generation zero. After its final line the **set of winners** stays fixed. Scores can keep changing. Use `discrete(law, m)` for any specified generation. In continuous time the answer lists all comparison roots in increasing y = exp(−t/M), hence decreasing time. The monic polynomial has rational coefficients in order of increasing degree. Each isolating interval contains one root, and the accompanying tuple lists all winners there. Each open cell has a sample value of y and its winners. A crossing of two losing candidates also splits a cell. In the square the sole interior crossing is at the positive root of y² + y − 1. The [tests](tests/exact.py) check this algebraically.

These computations are diagnostics. Subset enumeration is exponential, and polynomial degrees can grow rapidly with the denominators. No numerical premise is needed by the proofs.

## Sources and contributions

The static comparison follows [Abo Khamis et al., Lemma 3.10](https://homes.cs.washington.edu/~suciu/bag-containment-pods-2020.pdf). For prior entropy results see [Caputo and Sinclair](https://doi.org/10.3150/17-BEJ959) and [Caputo and Parisi](https://doi.org/10.5802/ahl.219). For the classical ancestral representation see [Baake and Baake](https://arxiv.org/abs/1606.05175). The finite probability space code in Fibre, Average and Shannon shares a source with the same author’s laminar entropy work. This checkout contains all project sources.

Joshua Nunley directed the research. OpenAI Codex (GPT-6) contributed extensively to the mathematics, manuscript, formalization, tests and review. The machine checks do not establish the extent of human review.
