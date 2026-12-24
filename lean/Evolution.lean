import Branching
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The continuous equation. The law obtained by hiding the ancestral partition
at time `t` is its only solution, which gives Theorem 5 in continuous time. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  {w : Partition V → ℝ} {p₀ : (∀ i, Y i) → ℝ}

/-- Differentiable solutions of the equation on the half-line from a probability
law. -/
structure Solves (w : Partition V → ℝ) (p : ℝ → (∀ i, Y i) → ℝ) : Prop where
  start : Prob (p 0)
  equation (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt p (recomb w (p t) - p t) (Set.Ici 0) t

variable [Nonempty V]

theorem recomb_branch (hp : Prob p₀) (t : ℝ) (y : ∀ i, Y i) (S : Finset V) :
    marg (recomb (flow w t) p₀) S y = branch w (fun D => marg p₀ D y) t whole S := by
  rw [marg_recomb hp]
  unfold branch
  refine sum_congr rfl fun R _ => ?_
  simp only [smul_eq_mul,inter_comm S]
  rfl

theorem flow_zero (w : Partition V → ℝ) (hp : Prob p₀) : recomb (flow w 0) p₀ = p₀ := by
  funext y
  rw [← marg_univ (recomb (flow w 0) p₀),recomb_branch hp,branch_zero,whole_parts,prod_singleton,
    univ_inter,marg_univ]

/-- The hidden ancestral partition gives a solution. -/
theorem flow_deriv (hw : Prob w) (hp : Prob p₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => recomb (flow w t) p₀)
      (recomb w (recomb (flow w t) p₀) - recomb (flow w t) p₀) t := by
  refine hasDerivAt_pi.mpr fun y => ?_
  let a (D : Finset V) : ℝ := marg p₀ D y
  have one : a ∅ = 1 := marg_empty hp y
  have e (s : ℝ) : recomb (flow w s) p₀ y = branch w a s whole univ := by
    rw [← marg_univ (recomb (flow w s) p₀),recomb_branch hp]
  have h := whole_deriv w a t univ
  have f : (∑ C, w C • branch w a t C univ - branch w a t whole univ) =
      (recomb w (recomb (flow w t) p₀) - recomb (flow w t) p₀) y := by
    rw [Pi.sub_apply,e]
    congr 1
    refine sum_congr rfl fun C _ => ?_
    rw [smul_eq_mul,branching hw one ht]
    refine congrArg (w C * ·) (prod_congr rfl fun D _ => ?_)
    rw [inter_univ,recomb_branch hp]
  rw [f] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall e)

theorem flow_solves (hw : Prob w) (hp : Prob p₀) : Solves w fun t => recomb (flow w t) p₀ where
  start := by rwa [flow_zero w hp]
  equation _ ht := (flow_deriv hw hp ht).hasDerivWithinAt

theorem marg_smooth (S : Finset V) (y : ∀ i, Y i) :
    ContDiff ℝ 1 fun p : (∀ i, Y i) → ℝ => marg p S y := by
  classical
  unfold marg
  refine ContDiff.sum fun x _ => ?_
  split_ifs
  · exact contDiff_apply ℝ ℝ x
  · exact contDiff_const

theorem field_smooth (w : Partition V → ℝ) :
    ContDiff ℝ 1 fun p : (∀ i, Y i) → ℝ => recomb w p - p := by
  refine ContDiff.sub (contDiff_pi.mpr fun y => ?_) contDiff_id
  unfold recomb splitLaw
  exact ContDiff.sum fun P _ => contDiff_const.mul (contDiff_prod fun B _ => marg_smooth B y)

/-- Uniqueness by local Lipschitz continuity of the polynomial field. -/
theorem solution_unique {p q : ℝ → (∀ i, Y i) → ℝ} (hp : Solves w p) (hq : Solves w q)
    (same : p 0 = q 0) {t : ℝ} (ht : 0 ≤ t) : p t = q t := by
  have cont {p : ℝ → (∀ i, Y i) → ℝ} (hp : Solves w p) : ContinuousOn p (Set.Icc 0 t) := fun s hs =>
    ((hp.equation s hs.1).mono Set.Icc_subset_Ici_self).continuousWithinAt
  have der {p : ℝ → (∀ i, Y i) → ℝ} (hp : Solves w p) : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt p (recomb w (p s) - p s) (Set.Ici s) s := fun s hs =>
    (hp.equation s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn (cont hp)
  obtain ⟨N,hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn (cont hq)
  let S : Set ((∀ i, Y i) → ℝ) := Metric.closedBall 0 (max M N)
  obtain ⟨K,hK⟩ := (field_smooth (Y := Y) w).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 (max M N)) (isCompact_closedBall 0 (max M N))
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ p => recomb w p - p) (s := fun _ => S)
    (fun _ _ => hK) (cont hp) (der hp)
    (fun s hs => mem_closedBall_zero_iff.mpr
      ((hM s (Set.Ico_subset_Icc_self hs)).trans (le_max_left _ _)))
    (cont hq) (der hq)
    (fun s hs => mem_closedBall_zero_iff.mpr
      ((hN s (Set.Ico_subset_Icc_self hs)).trans (le_max_right _ _)))
    same (Set.right_mem_Icc.mpr ht)

/-- The representation by the ancestral partition in continuous time. -/
theorem solution_rep (hw : Prob w) {p : ℝ → (∀ i, Y i) → ℝ} (hp : Solves w p) {t : ℝ}
    (ht : 0 ≤ t) : p t = recomb (flow w t) (p 0) :=
  solution_unique hp (flow_solves hw hp.start) (flow_zero w hp.start).symm ht

theorem solution_prob (hw : Prob w) {p : ℝ → (∀ i, Y i) → ℝ} (hp : Solves w p) {t : ℝ}
    (ht : 0 ≤ t) : Prob (p t) := by
  rw [solution_rep hw hp ht]
  exact prob_recomb (prob_flow hw ht) hp.start

/-- Theorem 5, equation (9) in continuous time. -/
theorem continuous_supremum [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w)
    {t : ℝ} (ht : 0 ≤ t) :
    IsLUB {r | ∃ p : ℝ → (∀ i, Y i) → ℝ, Solves w p ∧ 0 < TC (p 0) ∧ TC (p t) / TC (p 0) = r}
      (flowProfile w t) := by
  rw [← coef_flow hw ht]
  have h := supremum (Y := Y) hV (prob_flow hw ht)
  convert h using 3 with r
  constructor
  · rintro ⟨p,hp,pos,rfl⟩
    exact ⟨p 0,hp.start,pos,by rw [← solution_rep hw hp ht]⟩
  · rintro ⟨p,hp,pos,rfl⟩
    exact ⟨_,flow_solves hw hp,by rwa [flow_zero w hp],by rw [flow_zero w hp]⟩

end Recomb
#print axioms Recomb.flow_deriv
#print axioms Recomb.solution_unique
#print axioms Recomb.solution_rep
#print axioms Recomb.continuous_supremum
