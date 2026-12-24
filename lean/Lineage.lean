import Parents
import Transition
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Theorem 6, the exact formula. The law of the accumulated logarithmic
weight of one tagged lineage determines the profile, and the full site set is
always maximizing. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset MeasureTheory
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {J : Type} [Fintype J] [DecidableEq J] {s : J → ℝ}

/-- The increments decrease, so larger sets have larger averages. -/
theorem bracket_mono {q : ℝ} (lo : 0 < q) (hi : q ≤ 1) {a b : ℕ} (ha : 2 ≤ a) (ab : a ≤ b) :
    (a : ℝ) / (a - 1) * bracket a q ≤ b / (b - 1) * bracket b q := by
  let f (n : ℕ) : ℝ := (1 - (1 - q) ^ n) / q
  have fs (n : ℕ) : f (n + 1) = f n + (1 - q) ^ n := by
    simp only [f]
    field_simp
    ring
  have e {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) / (n - 1) * bracket n q = (n - f n) / (n - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have g : (n : ℝ) - 1 ≠ 0 := by linarith
    have g' : (n : ℝ) ≠ 0 := by linarith
    simp only [bracket,f]
    field_simp
  rw [e ha,e (ha.trans ab)]
  have r0 : 0 ≤ 1 - q := by linarith
  have r1 : 1 - q ≤ 1 := by linarith
  have low : ∀ n : ℕ, 1 ≤ n → (n - 1 : ℝ) * (1 - q) ^ n ≤ f n - 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [f,lo.ne']
    | succ n hn ih =>
        rw [fs,Nat.cast_succ]
        have p : (1 - q) ^ (n + 1) ≤ (1 - q) ^ n := pow_le_pow_of_le_one r0 r1 (by omega)
        have := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) n)
        linarith
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
      refine ih.trans ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast ha.trans h
      rw [fs,Nat.cast_succ,div_le_div_iff₀ (by linarith) (by linarith)]
      have := low n (by omega)
      nlinarith

/-- Weight of a sequence of parents. -/
def pathWeight (s : J → ℝ) {m : ℕ} (x : Fin m → J) : ℝ := ∏ i, s (x i)

/-- Accumulated logarithmic weight of a sequence of parents. -/
def pathSum (s : J → ℝ) {m : ℕ} (x : Fin m → J) : ℝ := ∑ i, -Real.log (s (x i))

/-- Law of a sum of `m` independent copies of `-log (s J)`, where `J` has
law `s`. -/
def walk (s : J → ℝ) (m : ℕ) : Measure ℝ :=
  ∑ x : Fin m → J, ENNReal.ofReal (pathWeight s x) • Measure.dirac (pathSum s x)

/-- The same sum with an independent Poisson number of terms. -/
def poissonWalk (s : J → ℝ) (r : NNReal) : Measure ℝ :=
  Measure.sum fun k : ℕ =>
    ENNReal.ofReal (Real.exp (-r) * r ^ k / k.factorial) • walk s k

variable (hs : Prob s)
include hs

theorem weight_nonneg {m : ℕ} (x : Fin m → J) : 0 ≤ pathWeight s x :=
  prod_nonneg fun i _ => hs.nn (x i)

theorem weight_sum (m : ℕ) : ∑ x : Fin m → J, pathWeight s x = 1 := by
  unfold pathWeight
  rw [← Fintype.sum_pow,hs.sum,one_pow]

theorem walk_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : ℕ) (f : ℝ → E) :
    ∫ z, f z ∂walk s m = ∑ x : Fin m → J, pathWeight s x • f (pathSum s x) := by
  unfold walk
  rw [integral_finsetSum_measure fun x _ => (integrable_dirac (by simp)).smul_measure (by simp)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (weight_nonneg hs x)]

theorem walk_prob (m : ℕ) : IsProbabilityMeasure (walk s m) := by
  constructor
  unfold walk
  simp only [Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => weight_nonneg hs x,weight_sum hs,ENNReal.ofReal_one]

theorem walk_nonneg (m : ℕ) : ∀ᵐ z ∂walk s m, 0 ≤ z := by
  rw [ae_iff]
  unfold walk
  simp only [Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,smul_eq_mul]
  refine sum_eq_zero fun x _ => ?_
  rw [Measure.dirac_apply]
  have : pathSum s x ∉ {a : ℝ | ¬ 0 ≤ a} := by
    simp only [Set.mem_ofPred_eq,not_not]
    exact sum_nonneg fun i _ => neg_nonneg.mpr (Real.log_nonpos (hs.nn _) (prob_le_one hs _))
  rw [Set.indicator_of_notMem this,mul_zero]

theorem poisson_prob (r : NNReal) : IsProbabilityMeasure (poissonWalk s r) := by
  constructor
  unfold poissonWalk
  have h (k : ℕ) := (walk_prob hs k).measure_univ
  simp only [Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,h,smul_eq_mul,mul_one]
  have p := ProbabilityTheory.hasSum_one_poissonMeasure r
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) p.summable,p.tsum_eq,
    ENNReal.ofReal_one]

theorem poisson_nonneg (r : NNReal) : ∀ᵐ z ∂poissonWalk s r, 0 ≤ z := by
  unfold poissonWalk
  rw [Measure.ae_sum_iff]
  exact fun k => Measure.ae_smul_measure (walk_nonneg hs k) _

theorem poisson_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : NNReal) {f : ℝ → E} (hf : Integrable f (poissonWalk s r)) :
    HasSum (fun k : ℕ => (Real.exp (-r) * r ^ k / k.factorial) • ∫ z, f z ∂walk s k)
      (∫ z, f z ∂poissonWalk s r) := by
  have h := hasSum_integral_measure hf
  have c (k : ℕ) : (ENNReal.ofReal (Real.exp (-r) * r ^ k / k.factorial)).toReal =
      Real.exp (-r) * r ^ k / k.factorial := ENNReal.toReal_ofReal (by positivity)
  simp only [integral_smul_measure,c] at h
  exact h

variable (pos : ∀ j, 0 < s j)
include pos

theorem exp_path {m : ℕ} (x : Fin m → J) : Real.exp (-pathSum s x) = pathWeight s x := by
  unfold pathSum pathWeight
  rw [sum_neg_distrib,neg_neg,Real.exp_sum]
  exact prod_congr rfl fun i _ => Real.exp_log (pos _)

theorem walk_moment (m r : ℕ) :
    ∫ z, Real.exp (-z) ^ r ∂walk s m = (∑ j, s j ^ (r + 1)) ^ m := by
  rw [walk_integral hs,Fintype.sum_pow]
  refine sum_congr rfl fun x _ => ?_
  rw [exp_path hs pos,smul_eq_mul,← pow_succ',pathWeight,← prod_pow]

omit pos in
theorem exp_integrable {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ∀ᵐ z ∂ν, 0 ≤ z) (r : ℕ) :
    Integrable (fun z => Real.exp (-z) ^ r) ν := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [h] with z hz
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))

theorem poisson_moment (t : NNReal) (r : ℕ) :
    ∫ z, Real.exp (-z) ^ r ∂poissonWalk s t = Real.exp (-(t * (1 - ∑ j, s j ^ (r + 1)))) := by
  have := poisson_prob hs t
  have h := poisson_integral hs t (exp_integrable hs (poisson_nonneg hs t) r)
  simp only [walk_moment hs pos] at h
  refine h.unique ?_
  have e := (NormedSpace.expSeries_div_hasSum_exp ((t : ℝ) * ∑ j, s j ^ (r + 1))).mul_left
    (Real.exp (-t))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add] at e
  have f (k : ℕ) : (Real.exp (-t) * t ^ k / k.factorial) • (∑ j, s j ^ (r + 1)) ^ k =
      Real.exp (-t) * ((t * ∑ j, s j ^ (r + 1)) ^ k / k.factorial) := by
    rw [mul_pow,smul_eq_mul]
    ring
  have g : -((t : ℝ) * (1 - ∑ j, s j ^ (r + 1))) = -t + t * ∑ j, s j ^ (r + 1) := by ring
  simp only [f]
  rw [g]
  exact e

omit hs pos

/-- Averaging one common weight over a law on nonnegative logarithmic weights. -/
theorem mixture_alt {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ∀ᵐ z ∂ν, 0 ≤ z) {S : Finset V}
    (hS : 2 ≤ S.card) : altPrice (fun A => ∫ z, Real.exp (-z) ^ (A.card - 1) ∂ν) S =
      S.card / (S.card - 1) * ∫ z, bracket S.card (Real.exp (-z)) ∂ν := by
  have i (r : ℕ) : Integrable (fun z => Real.exp (-z) ^ r) ν := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [h] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  rw [← integral_const_mul]
  have e (z : ℝ) : (S.card : ℝ) / (S.card - 1) * bracket S.card (Real.exp (-z)) =
      ∑ A ∈ S.powerset, sign A * Real.exp (-z) ^ (A.card - 1) / (S.card - 1) := by
    rw [← bracket_alt (Real.exp_pos _).ne' hS,altPrice,sum_div]
  simp only [e]
  rw [integral_finsetSum _ fun A _ => ((i _).const_mul _).div_const _,altPrice,sum_div]
  refine sum_congr rfl fun A _ => ?_
  rw [integral_div,integral_const_mul]

/-- The full set maximizes, and gives formula (13). -/
theorem mixture_profile (hV : 2 ≤ Fintype.card V) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ᵐ z ∂ν, 0 ≤ z) {z : Finset V → ℝ}
    (hz : ∀ A : Finset V, 2 ≤ A.card → z A = ∫ y, Real.exp (-y) ^ (A.card - 1) ∂ν) :
    (∀ S : Finset V, 2 ≤ S.card → altPrice z S ≤ altPrice z univ) ∧
    timeProfile z = Fintype.card V / (Fintype.card V - 1) *
      ∫ y, bracket (Fintype.card V) (Real.exp (-y)) ∂ν := by
  have full : (univ : Finset V).card = Fintype.card V := card_univ
  have e (S : Finset V) (hS : 2 ≤ S.card) : altPrice z S =
      ∫ y, S.card / (S.card - 1) * bracket S.card (Real.exp (-y)) ∂ν := by
    rw [alt_congr hz S,mixture_alt h hS,integral_const_mul]
  have top (S : Finset V) (hS : 2 ≤ S.card) : altPrice z S ≤ altPrice z univ := by
    rw [e S hS,e univ (by rwa [full])]
    refine integral_mono_ae ((bracket_integrable h (by omega)).const_mul _)
      ((bracket_integrable h (by omega)).const_mul _) ?_
    filter_upwards [h] with y hy
    exact bracket_mono (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) hS
      (card_le_card (subset_univ S))
  refine ⟨top,?_⟩
  rw [← integral_const_mul]
  have u := e univ (by rwa [full])
  rw [full] at u
  rw [← u]
  exact le_antisymm (profile_le hV top) (alt_le (by rwa [full]))

/-- Theorem 6, formula (13) in discrete time. -/
theorem lineage_discrete (hV : 2 ≤ Fintype.card V) (hs : Prob s) (pos : ∀ j, 0 < s j) (m : ℕ) :
    (∀ S : Finset V, 2 ≤ S.card → altPrice (fun A => joined (parents V s) A ^ m) S ≤
      altPrice (fun A => joined (parents V s) A ^ m) univ) ∧
    discreteProfile (parents V s) m = Fintype.card V / (Fintype.card V - 1) *
      ∫ z, (1 - (1 - (1 - Real.exp (-z)) ^ Fintype.card V) /
        (Fintype.card V * Real.exp (-z))) ∂walk s m := by
  have := walk_prob hs m
  refine mixture_profile hV (walk_nonneg hs m) fun A hA => ?_
  rw [walk_moment hs pos,joined_parents hs (card_pos.mp (by omega)),Nat.sub_add_cancel (by omega)]

/-- Theorem 6, formula (13) in continuous time. -/
theorem lineage_continuous (hV : 2 ≤ Fintype.card V) (hs : Prob s) (pos : ∀ j, 0 < s j)
    (t : NNReal) :
    (∀ S : Finset V, 2 ≤ S.card →
      altPrice (fun A => Real.exp (-(t * (1 - joined (parents V s) A)))) S ≤
        altPrice (fun A => Real.exp (-(t * (1 - joined (parents V s) A)))) univ) ∧
    flowProfile (parents V s) t = Fintype.card V / (Fintype.card V - 1) *
      ∫ z, (1 - (1 - (1 - Real.exp (-z)) ^ Fintype.card V) /
        (Fintype.card V * Real.exp (-z))) ∂poissonWalk s t := by
  have := poisson_prob hs t
  refine mixture_profile hV (poisson_nonneg hs t) fun A hA => ?_
  rw [poisson_moment hs pos,joined_parents hs (card_pos.mp (by omega)),
    Nat.sub_add_cancel (by omega)]

end Recomb
#print axioms Recomb.walk_moment
#print axioms Recomb.poisson_moment
#print axioms Recomb.mixture_profile
#print axioms Recomb.lineage_discrete
#print axioms Recomb.lineage_continuous
