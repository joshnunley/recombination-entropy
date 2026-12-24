import Rates
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Hidden random observation times. The probabilities of staying together are
averaged before the maximum is taken. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset MeasureTheory
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {T : Type} [MeasurableSpace T] {ν : Measure T}
  [IsProbabilityMeasure ν] {u : T → Partition V → ℝ}

/-- Law of the partition at a random time. -/
def observed (ν : Measure T) (u : T → Partition V → ℝ) (P : Partition V) : ℝ := ∫ t, u t P ∂ν

/-- Measurable families of partition laws. -/
structure Family (ν : Measure T) (u : T → Partition V → ℝ) : Prop where
  prob : ∀ᵐ t ∂ν, Prob (u t)
  measurable (P : Partition V) : AEStronglyMeasurable (fun t => u t P) ν

theorem Family.integrable (h : Family ν u) (P : Partition V) : Integrable (fun t => u t P) ν := by
  refine Integrable.of_bound (h.measurable P) 1 ?_
  filter_upwards [h.prob] with t ht
  rw [Real.norm_of_nonneg (ht.nn P)]
  exact prob_le_one ht P

theorem observed_sum (h : Family ν u) (F : Partition V → ℝ) :
    ∑ P, observed ν u P * F P = ∫ t, ∑ P, u t P * F P ∂ν := by
  rw [integral_finsetSum _ fun P _ => (h.integrable P).mul_const (F P)]
  exact sum_congr rfl fun P _ => (integral_mul_const _ _).symm

theorem prob_observed (h : Family ν u) : Prob (observed ν u) := by
  constructor
  · intro P
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.prob] with t ht
    exact ht.nn P
  · have s := observed_sum h fun _ => 1
    simp only [mul_one] at s
    rw [s]
    have e : ∀ᵐ t ∂ν, ∑ P, u t P = 1 := h.prob.mono fun t ht => ht.sum
    rw [integral_congr_ae e]
    simp

theorem joined_observed (h : Family ν u) (A : Finset V) :
    joined (observed ν u) A = ∫ t, joined (u t) A ∂ν := observed_sum h fun P => inside P A

variable {Y : V → Type} [∀ i, Fintype (Y i)]

theorem recomb_observed (h : Family ν u) (p : (∀ i, Y i) → ℝ) (y : ∀ i, Y i) :
    recomb (observed ν u) p y = ∫ t, recomb (u t) p y ∂ν := observed_sum h fun P => splitLaw P p y

theorem hidden_supremum [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (h : Family ν u) :
    IsLUB {r | ∃ p : (∀ i, Y i) → ℝ, Prob p ∧ 0 < TC p ∧
      TC (fun y => ∫ t, recomb (u t) p y ∂ν) / TC p = r}
      (timeProfile fun A => ∫ t, joined (u t) A ∂ν) := by
  have s := supremum (Y := Y) hV (prob_observed h)
  have e : timeProfile (joined (observed ν u)) = timeProfile fun A => ∫ t, joined (u t) A ∂ν :=
    congrArg timeProfile (funext (joined_observed h))
  rw [coef_profile (prob_observed h),e] at s
  have f (p : (∀ i, Y i) → ℝ) : (fun y => ∫ t, recomb (u t) p y ∂ν) = recomb (observed ν u) p :=
    (funext (recomb_observed h p)).symm
  simp only [f]
  exact s

variable [Nonempty V] {w : Partition V → ℝ}

/-- A random generation, kept hidden. -/
theorem random_generation [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsLUB {r | ∃ p : (∀ i, Y i) → ℝ, Prob p ∧ 0 < TC p ∧
      TC (fun y => ∫ m, (recomb w)^[m] p y ∂ν) / TC p = r}
      (timeProfile fun A => ∫ m, joined w A ^ m ∂ν) := by
  have h : Family ν (generation w) :=
    ⟨Filter.Eventually.of_forall (prob_generation hw),
      fun P => (measurable_of_countable _).aestronglyMeasurable⟩
  have s := hidden_supremum (Y := Y) hV h
  have e : timeProfile (fun A => ∫ m, joined (generation w m) A ∂ν) =
      timeProfile fun A => ∫ m, joined w A ^ m ∂ν := by
    refine profile_congr fun A hA => ?_
    simp only [joined_generation hw _ (card_pos.mp (by omega : 0 < A.card))]
  rw [e] at s
  convert s using 3 with r
  constructor
  · rintro ⟨p,hp,pos,rfl⟩
    exact ⟨p,hp,pos,by simp only [generation_rep hw hp]⟩
  · rintro ⟨p,hp,pos,rfl⟩
    exact ⟨p,hp,pos,by simp only [generation_rep hw hp]⟩

theorem flow_continuous (w : Partition V → ℝ) (P : Partition V) :
    Continuous fun t => flow w t P :=
  continuous_iff_continuousAt.mpr fun t => (evolve_backward w (atom P) whole t).continuousAt

/-- A random time for the continuous equation, kept hidden. -/
theorem random_time [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t) :
    IsLUB {r | ∃ p : ℝ → (∀ i, Y i) → ℝ, Solves w p ∧ 0 < TC (p 0) ∧
      TC (fun y => ∫ t, p t y ∂ν) / TC (p 0) = r}
      (timeProfile fun A => ∫ t, Real.exp (-(t * (1 - joined w A))) ∂ν) := by
  have h : Family ν (flow w) :=
    ⟨hν.mono fun t ht => prob_flow hw ht,fun P => (flow_continuous w P).aestronglyMeasurable⟩
  have s := hidden_supremum (Y := Y) hV h
  have e : timeProfile (fun A => ∫ t, joined (flow w t) A ∂ν) =
      timeProfile fun A => ∫ t, Real.exp (-(t * (1 - joined w A))) ∂ν := by
    refine profile_congr fun A hA => ?_
    simp only [joined_flow hw _ (card_pos.mp (by omega : 0 < A.card))]
  rw [e] at s
  convert s using 3 with r
  constructor
  · rintro ⟨p,hp,pos,rfl⟩
    refine ⟨p 0,hp.start,pos,?_⟩
    have m (y : ∀ i, Y i) : ∫ t, recomb (flow w t) (p 0) y ∂ν = ∫ t, p t y ∂ν :=
      integral_congr_ae (hν.mono fun t ht => by simp only [solution_rep hw hp ht])
    simp only [m]
  · rintro ⟨p,hp,pos,rfl⟩
    exact ⟨_,flow_solves hw hp,by rwa [flow_zero w hp],by simp only [flow_zero w hp]⟩

end Recomb
#print axioms Recomb.hidden_supremum
#print axioms Recomb.random_generation
#print axioms Recomb.random_time
