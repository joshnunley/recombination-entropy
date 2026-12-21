import Average

/-! Submodularity follows by summing the logarithm bound on each atom. -/
noncomputable section
open Finset
namespace Recomb.Law
variable {Ω V Y : Type} [Fintype Ω] (L : Law Ω) (X : V → Ω → Y)

theorem empty : L.H X ∅ = 0 := by
  have e (u : Ω) : L.mass X ∅ u = 1 := by simp [mass,cell,L.total]
  simp [H,e]

theorem increase : Monotone (L.H X) := by
  intro S T st
  apply sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (L.pos u).le
  apply neg_le_neg
  apply Real.log_le_log (L.positive X T u)
  exact sum_le_sum_of_subset_of_nonneg (nest X st) fun i _ _ => (L.pos i).le

variable [DecidableEq V]

theorem shannon : Submod (L.H X) := by
  refine ⟨L.empty X,?_⟩
  intro S T
  let m := L.mass X
  let r := fun w => m S w * m T w / (m (S ∪ T) w * m (S ∩ T) w)
  have h (U : Finset V) (w : Ω) : 0 < m U w := L.positive X U w
  have logsum : (∑ w, L.p w * Real.log (r w)) ≤ 0 := by
    calc
      _ ≤ ∑ w, L.p w * (r w - 1) := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (div_pos (mul_pos (h _ _) (h _ _)) (mul_pos (h _ _) (h _ _)))) (L.pos w).le
      _ ≤ 0 := by
        simp only [mul_sub, mul_one, sum_sub_distrib, L.total]
        exact sub_nonpos.mpr (L.log_budget X S T)
  have id (w : Ω) : L.p w * Real.log (r w) =
      (L.p w * -Real.log (m (S ∪ T) w) + L.p w * -Real.log (m (S ∩ T) w)) -
      (L.p w * -Real.log (m S w) + L.p w * -Real.log (m T w)) := by
    unfold r
    rw [Real.log_div (mul_pos (h S w) (h T w)).ne'
      (mul_pos (h (S ∪ T) w) (h (S ∩ T) w)).ne',
      Real.log_mul (h _ _).ne' (h _ _).ne', Real.log_mul (h _ _).ne' (h _ _).ne']
    ring
  simp only [id,sum_sub_distrib,sum_add_distrib] at logsum
  exact sub_nonpos.mp logsum

end Recomb.Law
#print axioms Recomb.Law.empty
#print axioms Recomb.Law.increase
#print axioms Recomb.Law.shannon
