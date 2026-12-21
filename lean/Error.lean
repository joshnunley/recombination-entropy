import Rare
import Mathlib.Tactic.Linarith

noncomputable section
open Finset
namespace Recomb
variable {I J V : Type} [Fintype I] [Fintype V] [Fintype J] [DecidableEq J]
  (K : Law I) (f : I → V → J) (L : Law Bool)

def allowance (n : ℕ) := 2 * n * (1 + uncertainty K)

theorem likely {u : ℝ} (lo : 0 < u) (hi : 2*u ≤ 1) (n : ℕ) :
    -Real.log ((1-u)^n) + (1 - (1-u)^n)*uncertainty K ≤ allowance K n * u := by
  have hu : 0 < 1-u := by linarith
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at a
  have b : (1-u)⁻¹ - 1 ≤ 2*u := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hu]
    nlinarith [mul_nonneg lo.le (show 0 ≤ 1-2*u by linarith)]
  have c : -Real.log ((1-u)^n) ≤ n * (2*u) := by
    rw [Real.log_pow,← mul_neg]
    exact mul_le_mul_of_nonneg_left (a.trans b) (Nat.cast_nonneg _)
  have d : 1 - (1-u)^n ≤ -Real.log ((1-u)^n) := by
    linarith [Real.log_le_sub_one_of_pos (pow_pos hu n)]
  refine (add_le_add c (mul_le_mul_of_nonneg_right (d.trans c) (nonnegative K))).trans ?_
  exact le_of_eq (by unfold allowance; ring)

variable [DecidableEq V]
theorem hidden (S : Finset V) (hi : 2*L.p true ≤ 1) :
    (S.card - expect K f S) * uncertainty L - allowance K (Fintype.card J) * L.p true ≤
      total (out K f L (repeatOn S)) := by
  let x := fun _ : J => false
  let A := fun r => clone (repeatOn S) (f r)
  have gap := overhead K (L.copies J) A x (fun _ _ _ => rfl)
  have eq : L.p false = 1 - L.p true := by
    have h := L.total
    rw [Fintype.sum_bool] at h; linarith
  have p : (L.copies J).p x = (1 - L.p true)^Fintype.card J := by
    simp [Law.copies,x,eq]
  simp only [p,A,clone_entropy] at gap
  change out K f L (repeatOn S) univ ≤ blockSum K f (L.H (repeatOn S)) + _ + _ at gap
  rw [descendants] at gap
  have a : singles (out K f L (repeatOn S)) = S.card * uncertainty L := by
    rw [← amount L S]
    simp only [singles,marginal]
  rw [total,a]
  linarith [likely K (L.pos true) hi (Fintype.card J)]

end Recomb
#print axioms Recomb.likely
#print axioms Recomb.hidden
