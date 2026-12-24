# From the paper to Lean

Every link below points to source. The names are in `Recomb`, and in `Recomb.Quantum` for density matrices. [Module order](lean/modules.txt) and [dependency paths](lean/Routes.lean.in) help trace the arguments. The [replay](evidence/clean.log) reports the checked declarations.

The proofs form two layers. The later modules state the results of the paper on partitions, with a separate finite alphabet at every site. They use an earlier layer with label maps, described [at the end](#the-label-layer).

## Definitions

* V is a finite set of sites. A `Partition V` is a partition of all of V. The partition law w is a real function with `Prob w`, nonnegative with sum one. Zero weights are allowed.
* Y i is the alphabet of site i. An input is a real function p on words `∀ i, Y i` with `Prob p`. [Words](lean/Words.lean) defines the marginal `marg p S`, the product law `splitLaw P p`, the update `recomb w p`, the relative entropy `TC p` to the product of the site marginals, and `hiddenCost w p`, which is J in (3). [tc_entropy](lean/Balance.lean) gives the entropy formula for T.
* [price and coef](lean/Coefficient.lean) are the ratio of a set and its maximum over the subsets of D with at least two sites, equation (1). `coef w univ` is c. [coef_lt_one](lean/Coefficient.lean) says that c < 1 exactly when every pair is separated with positive probability.
* `IsLUB`, `IsGLB`, `IsLeast` and `IsGreatest` state exact suprema, infima, minima and maxima. A supremum need not be attained.

## Theorem 1 and Lemma 2

| Claim | Lean |
|---|---|
| Lemma 2 for every normalized submodular function | [static_comparison](lean/Static.lean) |
| Entropy balance (3) with both equalities and the inequality | [balance, balance_loss, balance_le](lean/Balance.lean) |
| Bound (4) on the information about the partition | [hidden_bounds](lean/Hide.lean), [bit_hidden](lean/Bits.lean) |
| Theorem 1, exact supremum on given finite alphabets with at least two letters | [supremum](lean/Exact.lean) |
| The same with strictly positive inputs | [positive_supremum](lean/Exact.lean) |
| Independent randomization of the letters | [tc_noisy, tc_recomb_noisy, hidden_noisy](lean/Channel.lean) |
| Two bits with fair marginals, sharp fraction b² and the power series | [fair_series, fair_supremum](lean/Halves.lean) |

## Theorem 3 and Lemma 4

| Claim | Lean |
|---|---|
| Every limit of a sharp sequence is a product law | [sharp_limit](lean/Limits.lean) |
| Which product laws are limits, also with full-support inputs | [limit_iff, positive_limit_iff](lean/Limits.lean) |
| The supremum is not attained for 0 < c < 1 | [not_attained](lean/Limits.lean) |
| Estimate (6) | [site_quantitative](lean/Limits.lean) from [quantitative](lean/Quantitative.lean) |
| Both bounds on c − c_ε of order 1/log(1/ε) | [floor_rate](lean/Floors.lean) |

In [floor_rate](lean/Floors.lean) the constants may depend on w and the alphabets, as in the paper.

## Theorem 5

| Claim | Lean |
|---|---|
| Discrete representation (11) by the ancestral partition | [recomb_comp](lean/Refine.lean), [generation_rep](lean/Generations.lean) |
| Continuous representation (11), existence and uniqueness for (8) | [flow_solves, solution_unique, solution_rep](lean/Evolution.lean) |
| Probability that a set stays together | [joined_generation](lean/Generations.lean), [joined_flow](lean/Generator.lean) |
| Profile (9) in discrete and continuous time | [discrete_supremum](lean/Generations.lean), [continuous_supremum](lean/Evolution.lean) |
| Smallest base c, greatest rate 1 − c, the minimum in (10) | [least_base, greatest_rate, rate_minimum](lean/Rates.lean) |
| Expansion at time zero and submultiplicativity | [flow_expansion, flow_submul](lean/Rates.lean) |
| Loss rate (12), both forms | [solution_production, production_loss](lean/Production.lean) |
| The infimum in (10) | [production_infimum](lean/Production.lean) |
| Large-time bounds with the pair exponent | [large_times](lean/LargeTimes.lean) |
| Fair choices of two parents, d = 1/2 and a = (1 − 2^(1−n))/(n − 1) | [fair_rates](lean/Parents.lean) |
| Hidden random observation times | [random_generation, random_time](lean/Observation.lean) |
| The square, values 2/3 and 9/25 and the switch at 5 log((1 + √5)/2) | [square_answers, square_flow_values, square_switch](lean/Square.lean) |
| For rational w, finitely many changes of maximizer, at logarithms of algebraic numbers | [flow_polynomials, flow_changes, flow_maximizers](lean/Changes.lean) |
| Discrete comparisons decided by the largest remaining base | [discrete_order, discrete_stable](lean/Changes.lean) |

The transition probabilities of the ancestral partition are defined as the exponential of its generator in [Generator](lean/Generator.lean). [branching](lean/Branching.lean) proves that the blocks have independent histories, and [Evolution](lean/Evolution.lean) differentiates the resulting law. This replaces the integral equation obtained by conditioning on the first ring.

In the square each triple has the value (y² + y³)/2 in continuous time, with y = exp(−t/5). Version 1 of the paper prints an additional term −y⁵ for the triple. The maximizers and the switch are not affected.

## Quantum systems

A `State` is a positive semidefinite complex matrix of trace one on words, so the factors have any finite dimensions. [reduced](lean/Traces.lean) is the partial trace, `splitState P r` the tensor product of the reduced states and `recombState w r` the update. `vN` is the von Neumann entropy of the eigenvalues, and `totalCorrelation` is the sum of the one-site entropies minus the entropy of the state.

| Claim | Lean |
|---|---|
| Strong subadditivity, submodularity of the entropies | [strong](lean/Strong.lean), [quantum_sub](lean/Reduce.lean), [entropy_sub](lean/States.lean) |
| Concavity and additivity on products | [vN_concave](lean/Concave.lean), [split_spectral](lean/Additive.lean) |
| Theorem 1 for states and for positive definite states | [state_supremum](lean/States.lean) |
| Representation (11) and uniqueness | [state_generation, state_rep, state_unique](lean/StateTime.lean) |
| Profile (9) in discrete and continuous time | [state_discrete, state_continuous](lean/StateTime.lean) |
| Loss rate at a positive definite state | [vN_deriv, state_loss](lean/StateLoss.lean) |
| The infimum in (10) over positive definite states | [state_infimum](lean/StateLoss.lean) |

The profiles are the same functions of w as in the classical case, so `least_base` and `greatest_rate` give the best rates here too. The derivative of the entropy uses Klein’s inequality from both sides and continuity of the matrix logarithm.

## Theorem 6

| Claim | Lean |
|---|---|
| Independent choices of parents and the probability of staying together | [joined_parents](lean/Parents.lean) |
| The full set maximizes, formula (13) | [lineage_discrete, lineage_continuous](lean/Lineage.lean) |
| Item 1, unequal weights in discrete time | [unequal_limit](lean/Fragmentation.lean) |
| Item 2, continuous time | [continuous_limit](lean/Fragmentation.lean) |
| Item 3, equal weights in discrete time | [equal_limit, equal_infinite](lean/Fragmentation.lean) |
| Near-equal weights (15), and the normal profile when the variance grows | [near_equal, near_normal](lean/Fragmentation.lean) |
| Two equal weights, limit 1/e and transition at log n/log 2 | [binary_limit, binary_transition](lean/Fragmentation.lean) |
| Bounds (14) | [tails](lean/Tagged.lean) |

`walk s m` is the law of a sum of m independent copies of X, written as a sum over all paths, and `poissonWalk s t` has a Poisson number of terms with mean t. The formula is proved from the moments of W. The full tree of possible parents and its nonexplosion are not needed. [Triangular](lean/Triangular.lean) proves the central limit theorems by characteristic functions. The limits hold along any sequence with the number of sites tending to infinity.

## Not in Lean

* The statements on related work, including the comparisons with total variation cutoff.
* Running times, and that the procedures of Section 4 terminate as programs. Lean proves the facts they use, namely rational polynomials, finitely many algebraic changes and the stability of the dominance test.
* The correctness of [profiles.py](profiles.py). The [exact examples](tests/exact.py) exercise it independently, and no proof uses them.

## The label layer

These modules present a partition by a map of labels. They were the content of v1.0.0.

### Models and hypotheses

* The finite site type is V. A partition index r has positive probability K.p r in [Law](lean/Fibre.lean). Discard zero weights first. The label f r i tells site i which of the independent samples to read. Equal labels constitute a block. Empty labels have no effect. Taking J = V and one representative label for each occupied block works in every example. For the paper’s constants choose one index per distinct partition. Splitting an index into duplicate tags can change the explicit error bounds.
* L and X present a joint law on a finite sample space Ω. Take Ω to be the positive support with its actual masses, and X i the observation at site i. This allows forbidden words. Distinct finite alphabets can be embedded in one finite Y by site tags, preserving all entropies and all pattern probabilities for valid letters. The main comparison allows any observation type Y, since only finitely many values occur.
* [H](lean/Fibre.lean) is the expectation of minus the log of the mass of a joint observation, with natural logarithms. [total](lean/Surplus.lean) subtracts the full entropy from the sum of all one-site entropies. [out](lean/Contraction.lean) is an entropy set function, evaluated after the tag and all parental samples are drawn and the tag is hidden. The output array of word probabilities is [averaged](lean/Selector.lean). [array_out](lean/Charge.lean) proves the agreement.
* [Controls](lean/Surplus.lean) tests the unnormalized left sides |S|−E k(S) against q(|S|−1) for all |S|≥2. For the article, q=c is the largest ratio in this nonempty finite list. [Universal](lean/Sharp.lean) tests the output inequality on all laws with positive input total correlation. Dividing by the positive input value gives the ratio in Theorem 1.

### Universal comparison

[sharp](lean/Sharp.lean) proves `Universal K f q ↔ Controls K f q`. Neither implication assumes a static inequality, a value of the optimal constant or an entropy approximation.

1. [CoreSplit](lean/CoreSplit.lean), [Layers](lean/Layers.lean) and [Minorant](lean/Minorant.lean) prove the conditioning and level-set comparison as an implication for linear tests. [Controls.bound](lean/Surplus.lean) specializes it to normalized increasing submodular functions. The modular shift for general submodular functions is in [Static](lean/Static.lean). This is a proof of a prior static result.
2. [Shannon](lean/Shannon.lean) proves the requisite entropy properties from [finite cells](lean/Fibre.lean) and [averages](lean/Average.lean). [Copies](lean/Copies.lean) and [Offspring](lean/Offspring.lean) factor the fixed-partition atoms and entropy. [Likelihood](lean/Likelihood.lean) proves the cross-entropy bound including unreachable query values. [Mixture](lean/Mixture.lean) and [Contraction](lean/Contraction.lean) give concavity, the one-site identity and contraction.
3. [Flag](lean/Flag.lean), [Rare](lean/Rare.lean), [Error](lean/Error.lean) and [witness](lean/Sharp.lean) build a violating input for any failed test. One shared Boolean variable is repeated on S. For u≤1/2 the Lean error is at most 2|J|u(1+H(K)), which suffices for a strict violation. The tighter nuH(w) in (4), recoverable randomized letter kernels and full-support smoothing are in the later layer.

### Quantitative estimate

Here J in the article means the selector cost. Use parent labels in V. [Local](lean/Subset.lean) requires d≥0 and the tests for all S⊆D. The value d=c_D satisfies this even for fewer than two sites. [Floor](lean/Marginal.lean) requires each **positive** one-site atom outside D to be at least ε. This slightly weaker premise allows the unused tags of other sites, even when their alphabets differ. The paper requires every allowed letter there to have mass at least ε. Do not drop this last requirement in the definition of the paper’s constrained supremum.

* [Reverse](lean/Reverse.lean) proves the scalar bound by derivative signs on each side of one. [Divergence](lean/Divergence.lean) proves both KL comparisons on normalized arrays with zeros. [Hellinger](lean/Hellinger.lean) and [Tensor](lean/Tensor.lean) prove triangle, data processing and the √n bound using n independent copies.
* [Patterns](lean/Patterns.lean), [Relabel](lean/Relabel.lean) and [Prefix](lean/Prefix.lean) prove composition by common refinement, idempotence and the prefix sum estimate, including the bound of n on the labels needed in each prefix. [Selector](lean/Selector.lean) controls each supported component by the actual weighted sum of divergences. [stable_product](lean/Stability.lean) derives pair separation from the tests with c<1 and gives (7).
* [Attach](lean/Attach.lean) and [Marginal](lean/Marginal.lean) attach independent regular coordinates and prove the density bound. [Arrays](lean/Arrays.lean) and [Charge](lean/Charge.lean) identify the sampled law and give (3). [Subset](lean/Subset.lean) and [Restricted](lean/Restricted.lean) separate the outside labels, mask their observations and prove contraction on D. [Regular](lean/Regular.lean) identifies the residual divergence exactly.
* [quantitative](lean/Quantitative.lean) proves (6), with B=4A² as in the paper. The same file proves `finite_gap`. For c<1, 0<ε≤1 and positive total correlation the shortfall from c is at least (c−d)/(1+K₀), where K₀ = 4A²(2+n log(1/ε)). [marginal_gap](lean/Quantitative.lean) specializes to D empty and d=0. This proves a finite lower bound on the shortfall.

### Time profiles

[Alternating](lean/Alternating.lean) and [Collision](lean/Collision.lean) prove (9) as an equivalence of universal comparisons with the signed-sum tests. The auxiliary function `together` counts common labels, so it is an indicator for nonempty sets. The coefficient `sign` vanishes at sizes zero and one.

* [Cylinder](lean/Cylinder.lean) identifies the probability of any specified pattern on a subset with a product-and-average kernel. [Refinement](lean/Refinement.lean) proves kernel composition and multiplication of the probabilities of keeping a nonempty subset together, using fresh independent draws for different parents.
* [Ancestry](lean/Ancestry.lean) constructs an actual plan at every generation. `Plan.trace_kernel` proves iteration, `Plan.trace_chance` proves the powers and `Plan.generation` gives the exact tests for the resulting update. At zero every subset has probability one of staying together. Full-word cylinders identify finite laws.
* [Subdivision](lean/Subdivision.lean) and [Lazy](lean/Lazy.lean) prove profile comparison under independent splitting, then under splitting with probability u in [0,1]. [sharp_flow](lean/Exponential.lean) identifies the bound exp(−(1−c)t) for all the explicit continuous profiles at every nonnegative time with the one-step universal comparison at c≥0. The forward estimate uses u=t/m and the exponential limit. The reverse compares right derivatives at zero. This is a different proof of the envelope in (10). The later layer does not use it.

### Occupancy

[Occupancy](lean/Occupancy.lean) computes the expected number of occupied leaves for a fixed positive finite weight vector. [FullSet](lean/FullSet.lean) proves decreasing increments and the universal bound equivalence for the full set with at least two sites. [Tagged](lean/Tagged.lean) evaluates the size-biased formula and proves (14) with z=np, 0<p≤1 and n positive.
