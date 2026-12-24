import Tagged
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! The bracket as a function of one tagged logarithmic weight. It is close to
one fixed continuous function, so its averages follow from weak limits. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
namespace Recomb

/-- The limiting profile for equal weights. -/
def occ (a : ℝ) : ℝ := if a = 0 then 0 else 1 - (1 - Real.exp (-a)) / a

theorem occ_bounds {a : ℝ} (ha : 0 < a) :
    0 ≤ occ a ∧ occ a ≤ 1 ∧ 1 - 1 / a ≤ occ a ∧ occ a ≤ a / 2 := by
  have e : occ a = 1 - (1 - Real.exp (-a)) / a := if_neg ha.ne'
  have x := Real.add_one_le_exp (-a)
  have y : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have z : Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
    have pos : 0 < 1 + a + a ^ 2 / 2 := by positivity
    have inv : Real.exp (-a) ≤ (1 + a + a ^ 2 / 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ pos (Real.quadratic_le_exp_of_nonneg ha.le)
    refine inv.trans ?_
    rw [inv_le_iff_one_le_mul₀ pos]
    nlinarith [sq_nonneg (a ^ 2)]
  rw [e]
  refine ⟨?_,?_,?_,?_⟩
  · rw [sub_nonneg,div_le_one ha]
    linarith
  · exact sub_le_self _ (div_nonneg (by linarith) ha.le)
  · refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ ha.le) 1
    linarith [Real.exp_pos (-a)]
  · rw [sub_le_comm,le_div_iff₀ ha]
    nlinarith

theorem occ_continuous {a : ℝ} (ha : 0 < a) : ContinuousAt occ a := by
  have h : ContinuousAt (fun a : ℝ => 1 - (1 - Real.exp (-a)) / a) a :=
    ContinuousAt.sub continuousAt_const
      (ContinuousAt.div (by fun_prop) continuousAt_id ha.ne')
  refine h.congr ?_
  filter_upwards [lt_mem_nhds ha] with b hb
  exact (if_neg hb.ne').symm

/-- The bracket is uniformly close to the limiting profile. -/
theorem bracket_close {q : ℝ} (lo : 0 < q) (hi : q ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    |bracket n q - occ (n * q)| ≤ 1 / (n - 1) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n : ℝ) * q := by positivity
  have e : bracket n q - occ (n * q) = ((1 - q) ^ n - Real.exp (-q) ^ n) / (n * q) := by
    have : Real.exp (-(n * q)) = Real.exp (-q) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [bracket,occ,if_neg pos.ne',this]
    ring
  have x := Real.add_one_le_exp (-q)
  have z : Real.exp (-q) ≤ 1 - q + q ^ 2 / 2 := by
    have := (occ_bounds lo).2.2.2
    rw [occ,if_neg lo.ne',sub_le_comm,le_div_iff₀ lo] at this
    nlinarith
  have b := abs_pow_sub_pow_le (1 - q) (Real.exp (-q)) n
  have m : max |1 - q| |Real.exp (-q)| = Real.exp (-q) := by
    rw [abs_of_nonneg (by linarith),abs_of_pos (Real.exp_pos _)]
    exact max_eq_right (by linarith)
  have d : |1 - q - Real.exp (-q)| ≤ q ^ 2 / 2 := by
    rw [abs_sub_comm,abs_of_nonneg (by linarith)]
    linarith
  rw [m] at b
  have w : (((n - 1 : ℕ) : ℝ) * q) * Real.exp (-q) ^ (n - 1) ≤ 1 := by
    rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (((n - 1 : ℕ) : ℝ) * q)]
  rw [Nat.cast_sub (by omega),Nat.cast_one] at w
  have p : 0 ≤ Real.exp (-q) ^ (n - 1) := by positivity
  rw [e,abs_div,abs_of_pos pos,div_le_div_iff₀ pos (by linarith),one_mul]
  calc
    _ ≤ (q ^ 2 / 2 * n * Real.exp (-q) ^ (n - 1)) * (n - 1) :=
      mul_le_mul_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right d (by positivity)) p)) (by linarith)
    _ = n * q / 2 * ((n - 1) * q * Real.exp (-q) ^ (n - 1)) := by ring
    _ ≤ n * q / 2 * 1 := mul_le_mul_of_nonneg_left w (by positivity)
    _ ≤ _ := by linarith

/-- The limiting profile of a centered logarithmic weight. -/
def limitProfile (y : ℝ) : ℝ := occ (Real.exp (-y))

theorem limitProfile_continuous : Continuous limitProfile :=
  continuous_iff_continuousAt.mpr fun y =>
    ContinuousAt.comp (f := fun y => Real.exp (-y)) (occ_continuous (Real.exp_pos _)) (by fun_prop)

theorem limitProfile_unit (y : ℝ) : 0 ≤ limitProfile y ∧ limitProfile y ≤ 1 :=
  ⟨(occ_bounds (Real.exp_pos _)).1,(occ_bounds (Real.exp_pos _)).2.1⟩

theorem limitProfile_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) : Integrable (fun y => limitProfile (f y)) ν :=
  Integrable.of_bound (limitProfile_continuous.measurable.comp hf).aestronglyMeasurable 1
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (limitProfile_unit _).1]
      exact (limitProfile_unit _).2)

theorem bracket_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ∀ᵐ z ∂ν, 0 ≤ z) {n : ℕ}
    (hn : 0 < n) : Integrable (fun z => bracket n (Real.exp (-z))) ν := by
  have m : Measurable fun z : ℝ => bracket n (Real.exp (-z)) := by
    unfold bracket
    fun_prop
  refine Integrable.of_bound m.aestronglyMeasurable 1 ?_
  filter_upwards [h] with z hz
  obtain ⟨a,b⟩ := tails (Real.exp_pos (-z)) (Real.exp_le_one_iff.mpr (by linarith)) hn
  rw [Real.norm_of_nonneg ((le_max_left _ _).trans a)]
  exact b.trans (min_le_left _ _)

/-- Away from zero the profile is close to a step. -/
theorem limitProfile_step {y δ : ℝ} (h : δ < |y|) :
    |limitProfile y - if y ≤ 0 then 1 else 0| ≤ Real.exp (-δ) := by
  obtain ⟨a,b,c,d⟩ := occ_bounds (Real.exp_pos (-y))
  unfold limitProfile
  split_ifs with s
  · rw [abs_of_nonpos s] at h
    rw [abs_sub_comm,abs_of_nonneg (by linarith)]
    have : 1 / Real.exp (-y) = Real.exp y := by rw [Real.exp_neg,one_div,inv_inv]
    rw [this] at c
    linarith [Real.exp_le_exp.mpr (by linarith : y ≤ -δ)]
  · rw [abs_of_pos (not_le.mp s)] at h
    rw [sub_zero,abs_of_nonneg a]
    linarith [Real.exp_le_exp.mpr (by linarith : -y ≤ -δ),Real.exp_pos (-y)]

section limits
variable {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]

theorem scale_char (ρ : Measure ℝ) (c τ u : ℝ) :
    charFun (ρ.map fun z => (z - c) / τ) u =
      Complex.exp (-(u * c / τ : ℝ) * Complex.I) * charFun ρ (u / τ) := by
  rw [charFun_apply_real,integral_map (by fun_prop) (by fun_prop),charFun_apply_real,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A probability measure with its topology of weak convergence. -/
def lawOf (ρ : Measure ℝ) (h : IsProbabilityMeasure ρ) : ProbabilityMeasure ℝ := ⟨ρ,h⟩

theorem scaled_prob (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (c τ : ℝ) :
    IsProbabilityMeasure (ρ.map fun z => (z - c) / τ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

/-- Lévy's theorem for centered and scaled weights. -/
theorem weak_limit {c τ : ℕ → ℝ} {x : ℝ} {σ : NNReal}
    (h : ∀ u : ℝ, Tendsto (fun n => Complex.exp (-(u * c n / τ n : ℝ) * Complex.I) *
      charFun (ν n) (u / τ n)) atTop (𝓝 (Complex.exp (u * x * Complex.I - σ * u ^ 2 / 2)))) :
    Tendsto (fun n => lawOf _ (scaled_prob (ν n) (c n) (τ n))) atTop
      (𝓝 (lawOf (gaussianReal x σ) inferInstance)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro u
  simp only [lawOf,ProbabilityMeasure.coe_mk,scale_char]
  rw [charFun_gaussianReal]
  exact h u

/-- A diverging scale turns the profile into a step. -/
theorem step_limit {c τ : ℕ → ℝ} {x : ℝ} (hτ : Tendsto τ atTop atTop)
    (h : ∀ u : ℝ, Tendsto (fun n => Complex.exp (-(u * c n / τ n : ℝ) * Complex.I) *
      charFun (ν n) (u / τ n)) atTop (𝓝 (Complex.exp (u * x * Complex.I - (1 : NNReal) * u ^ 2 / 2)))) :
    Tendsto (fun n => ∫ z, limitProfile (z - c n) ∂ν n) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-x))) := by
  let ρ (n : ℕ) : Measure ℝ := (ν n).map fun z => (z - c n) / τ n
  have pρ (n : ℕ) : IsProbabilityMeasure (ρ n) := Measure.isProbabilityMeasure_map (by fun_prop)
  have weak := weak_limit h
  have na : NullSingletonClass (gaussianReal x 1) := nullSingletonClass_gaussianReal one_ne_zero
  have value : (gaussianReal x 1).real (Set.Iic 0) = cdf (gaussianReal 0 1) (-x) := by
    rw [cdf_eq_real,← zero_add x,← gaussianReal_map_add_const x,
      map_measureReal_apply (by fun_prop) measurableSet_Iic,zero_add]
    congr 1
    ext y
    simp only [Set.mem_preimage,Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have sets {E : Set ℝ} (null : gaussianReal x 1 (frontier E) = 0) :
      Tendsto (fun n => (ρ n).real E) atTop (𝓝 ((gaussianReal x 1).real E)) := by
    have t := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak null
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t
  have half := sets (E := Set.Iic 0) (by rw [frontier_Iic]; exact measure_singleton _)
  rw [value] at half
  have small := tendsto_measure_Icc (gaussianReal x 1) 0
  rw [Metric.tendsto_atTop] at half ⊢
  intro ε hε
  obtain ⟨δ,hδ,inner⟩ : ∃ δ > 0, (gaussianReal x 1).real (Set.Icc (0 - δ) (0 + δ)) < ε / 4 := by
    have s := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp small
    rw [ENNReal.toReal_zero] at s
    have e := s.eventually_lt_const (by positivity : 0 < ε / 4)
    obtain ⟨δ,pos,sub⟩ := Metric.eventually_nhds_iff.mp e
    refine ⟨δ / 2,by positivity,sub ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith
  have mid := (sets (E := Set.Icc (0 - δ) (0 + δ)) (by
    rw [frontier_Icc (by linarith)]
    exact (Set.toFinite _).measure_zero _)).eventually_lt_const inner
  have tail : Tendsto (fun n => Real.exp (-(δ * τ n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hτ.const_mul_atTop hδ)
  obtain ⟨N,hN⟩ := half (ε / 4) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (mid.and ((tail.eventually_lt_const (by positivity : 0 < ε / 4)).and (hτ.eventually_gt_atTop 0)))
  refine ⟨max N M,fun n hn => ?_⟩
  have a := hN n (le_of_max_le_left hn)
  obtain ⟨b,d,tp⟩ := hM n (le_of_max_le_right hn)
  have change : ∫ z, limitProfile (z - c n) ∂ν n = ∫ y, limitProfile (τ n * y) ∂ρ n := by
    simp only [ρ]
    have m : Continuous fun y => limitProfile (τ n * y) :=
      limitProfile_continuous.comp (continuous_const.mul continuous_id)
    rw [integral_map (by fun_prop) m.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [mul_div_cancel₀ _ tp.ne']
  have close : |∫ y, limitProfile (τ n * y) ∂ρ n - (ρ n).real (Set.Iic 0)| ≤
      (ρ n).real (Set.Icc (0 - δ) (0 + δ)) + Real.exp (-(δ * τ n)) := by
    have i1 := limitProfile_integrable (ρ n) (f := fun y => τ n * y) (by fun_prop)
    have i2 : Integrable ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) (ρ n) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have i3 : Integrable ((Set.Icc (0 - δ) (0 + δ)).indicator (1 : ℝ → ℝ)) (ρ n) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    rw [← integral_indicator_one measurableSet_Iic,← integral_sub i1 i2]
    refine (abs_integral_le_integral_abs).trans ?_
    have bound : ∫ y, ((Set.Icc (0 - δ) (0 + δ)).indicator (1 : ℝ → ℝ) y +
        Real.exp (-(δ * τ n))) ∂ρ n =
        (ρ n).real (Set.Icc (0 - δ) (0 + δ)) + Real.exp (-(δ * τ n)) := by
      rw [integral_add i3 (integrable_const _),integral_indicator_one measurableSet_Icc,
        integral_const,probReal_univ,one_smul]
    rw [← bound]
    refine integral_mono (i1.sub i2).abs (i3.add (integrable_const _)) fun y => ?_
    simp only [Set.indicator_apply,Set.mem_Iic,Set.mem_Icc,Pi.one_apply]
    by_cases far : δ < |y|
    · have s := limitProfile_step (y := τ n * y) (δ := δ * τ n)
        (by rw [abs_mul,abs_of_pos tp,mul_comm]; exact mul_lt_mul_of_pos_left far tp)
      have same : τ n * y ≤ 0 ↔ y ≤ 0 := by
        rw [mul_nonpos_iff]
        constructor
        · rintro (h | h)
          · exact h.2
          · linarith [h.1]
        · exact fun h => Or.inl ⟨tp.le,h⟩
      simp only [same] at s
      refine s.trans (le_add_of_nonneg_left ?_)
      split_ifs <;> norm_num
    · have near := abs_le.mp (not_lt.mp far)
      rw [if_pos (⟨by linarith [near.1],by linarith [near.2]⟩ : 0 - δ ≤ y ∧ y ≤ 0 + δ)]
      have u := limitProfile_unit (τ n * y)
      have e := Real.exp_pos (-(δ * τ n))
      rw [abs_le]
      split_ifs <;> constructor <;> linarith
  rw [change]
  rw [Real.dist_eq] at a ⊢
  calc
    _ ≤ |∫ y, limitProfile (τ n * y) ∂ρ n - (ρ n).real (Set.Iic 0)| +
        |(ρ n).real (Set.Iic 0) - cdf (gaussianReal 0 1) (-x)| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- Without rescaling the limit is a Gaussian average of the profile. -/
theorem average_limit {c : ℕ → ℝ} {x : ℝ} {σ : NNReal}
    (h : ∀ u : ℝ, Tendsto (fun n => Complex.exp (-(u * c n / 1 : ℝ) * Complex.I) *
      charFun (ν n) (u / 1)) atTop (𝓝 (Complex.exp (u * x * Complex.I - σ * u ^ 2 / 2)))) :
    Tendsto (fun n => ∫ z, limitProfile (z - c n) ∂ν n) atTop
      (𝓝 (∫ y, limitProfile y ∂gaussianReal x σ)) := by
  have weak := weak_limit (τ := fun _ => 1) h
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at weak
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    limitProfile limitProfile_continuous 1 fun y => by
      rw [Real.norm_of_nonneg (limitProfile_unit _).1]
      exact (limitProfile_unit _).2
  have w := weak f
  have e (n : ℕ) : ∫ y, f y ∂((ν n).map fun z => (z - c n) / 1) =
      ∫ z, limitProfile (z - c n) ∂ν n := by
    rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
    simp only [div_one]
    rfl
  simp only [lawOf,ProbabilityMeasure.coe_mk,e] at w
  exact w

theorem size_factor {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => 1 / ((N n : ℝ) - 1)) atTop (𝓝 0) ∧
      Tendsto (fun n => (N n : ℝ) / (N n - 1)) atTop (𝓝 1) := by
  have inv : Tendsto (fun n => 1 / ((N n : ℝ) - 1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.comp hN))
  refine ⟨inv,?_⟩
  have := inv.const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 2] with n hn
  have : (2 : ℝ) ≤ N n := by exact_mod_cast hn
  have g : (N n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The finite profile and its limiting form differ by a vanishing amount. -/
theorem finite_profile {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (h : ∀ n, ∀ᵐ z ∂ν n, 0 ≤ z)
    {L : ℝ} (lim : Tendsto (fun n => ∫ z, limitProfile (z - Real.log (N n)) ∂ν n) atTop (𝓝 L)) :
    Tendsto (fun n => (N n : ℝ) / (N n - 1) * ∫ z, bracket (N n) (Real.exp (-z)) ∂ν n) atTop
      (𝓝 L) := by
  obtain ⟨inv,fac⟩ := size_factor hN
  have diff : Tendsto (fun n => ∫ z, bracket (N n) (Real.exp (-z)) ∂ν n -
      ∫ z, limitProfile (z - Real.log (N n)) ∂ν n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ inv
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    have pos : (0 : ℝ) < N n := by exact_mod_cast (by omega : 0 < N n)
    have i1 := bracket_integrable (h n) (by omega : 0 < N n)
    have i2 := limitProfile_integrable (ν n) (f := fun z => z - Real.log (N n)) (by fun_prop)
    rw [← integral_sub i1 i2]
    have b := norm_integral_le_of_norm_le_const (μ := ν n) (C := 1 / ((N n : ℝ) - 1))
      (f := fun z => bracket (N n) (Real.exp (-z)) - limitProfile (z - Real.log (N n))) (by
        filter_upwards [h n] with z hz
        have c := bracket_close (Real.exp_pos (-z)) (Real.exp_le_one_iff.mpr (by linarith)) hn
        have e : limitProfile (z - Real.log (N n)) = occ (N n * Real.exp (-z)) := by
          rw [limitProfile,neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log pos]
        rw [e,Real.norm_eq_abs]
        exact c)
    rwa [probReal_univ,mul_one] at b
  have t := fac.mul (diff.add lim)
  simpa only [zero_add,one_mul,sub_add_cancel] using t

end limits
end Recomb
#print axioms Recomb.bracket_close
#print axioms Recomb.step_limit
#print axioms Recomb.average_limit
#print axioms Recomb.finite_profile
