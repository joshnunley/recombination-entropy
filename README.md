# Sharp entropy contraction for recombination

Verification companion to Joshua Nunley’s paper. Version 2 of the preprint cites tag v2.0.0, version 1 cites tag v1.0.0. Tag v2.0.0 adds Lean proofs of the results which the first tag left to the written text. The paper is distributed separately.

[Proof map](PROOFS.md) · [Reproduction](VERIFY.md) · [Lean sources](lean/) · [Replay record](evidence/clean.log)

A random partition divides the coordinates among independent copies of a joint sample. Forget the partition. What fraction of the initial total correlation can survive? Over inputs with varying marginals, take each subset S of size at least two and count how many parental samples it uses. Subtract the expected count from the number of sites in S, divide by |S|−1, then take the largest value. This gives the sharp fraction.

Lean proves

* Theorem 1 as an exact supremum on any finite alphabets with at least two letters, also with strictly positive inputs, and Lemma 2 for every normalized submodular function,
* Theorem 3, which product laws are limits of sharp sequences and the logarithmic rate under a floor on the marginals,
* Theorem 5 in discrete and in continuous time, with the ancestral partition, the best rates, the entropy production constant, the large-time bounds, the square and the changes of maximizer,
* Theorem 6 with all its limits, and the limits for near-equal weights,
* Theorems 1 and 5 for density matrices. Strong subadditivity is proved here from the spectral theorem.

Running times and the correctness of the companion program are not formalized. The [map](PROOFS.md) gives the statements, the scope and the places where Lean follows a different argument from the paper.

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

The static comparison follows [Abo Khamis et al., Lemma 3.10](https://homes.cs.washington.edu/~suciu/bag-containment-pods-2020.pdf). For prior entropy results see [Caputo and Sinclair](https://doi.org/10.3150/17-BEJ959) and [Caputo and Parisi](https://doi.org/10.5802/ahl.219). For the classical ancestral representation see [Baake and Baake](https://arxiv.org/abs/1606.05175). The finite probability space code in Fibre, Average and Shannon shares a source with the same author’s [laminar entropy work](https://github.com/joshnunley/laminar-entropy), and Spectral, Relative, Strong and Reduce are taken from it. This checkout contains all project sources.

Joshua Nunley directed the research. OpenAI Codex (GPT-6) contributed extensively to the mathematics, manuscript, formalization, tests and review. Claude (Anthropic) formalized the parts added after v1.0.0 in Lean (38 of 82 modules), working from written proofs by OpenAI Codex, which also wrote the remaining modules. The machine checks do not establish the extent of human review.
