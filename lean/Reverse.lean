import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt

/-! Pointwise reverse relative-entropy estimate, including zero. -/
noncomputable section
open Real Set
namespace Recomb

private def gap (M y : ℝ) :=
  (2 + log M) * (y-1)^2 - (2*y^2*log y - y^2 + 1)

private theorem gap_d (M : ℝ) {y : ℝ} (h : 0 < y) :
    HasDerivAt (gap M) (2*(2+log M)*(y-1) - 4*y*log y) y := by
  have d := hasDerivAt_id' y
  convert ((((d.sub_const 1).pow 2).const_mul (2 + log M)).sub
    ((((d.pow 2).const_mul 2).mul (d.log h.ne')).sub (d.pow 2) |>.add_const 1)) using 1
  all_goals first | rfl | simp only [Pi.pow_apply]; field_simp; ring

theorem reverse_point {M y : ℝ} (hm : 1 ≤ M) (hy : 0 ≤ y) (hb : y^2 ≤ M) :
    2*y^2*log y - y^2 + 1 ≤ (2 + log M) * (y-1)^2 := by
  have lm := log_nonneg hm
  rcases hy.eq_or_lt with rfl|pos
  · simp; linarith
  have z : gap M 1 = 0 := by simp [gap]
  apply sub_nonneg.mp
  change 0 ≤ gap M y
  rw [← z]
  rcases le_total y 1 with small|large
  · have d : ∀ x ∈ Icc y 1, 0 < x := fun _ hx => pos.trans_le hx.1
    refine antitoneOn_of_deriv_nonpos (convex_Icc y 1)
      (fun x hx => (gap_d M (d x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (gap_d M (d x (interior_subset hx))).differentiableAt.differentiableWithinAt)
      ?_ (left_mem_Icc.mpr small) (right_mem_Icc.mpr small) small
    intro x hx
    have ho := interior_subset hx
    have xp := d x ho
    rw [(gap_d M xp).deriv]
    have e := log_le_sub_one_of_pos (inv_pos.mpr xp)
    rw [log_inv] at e
    have w := mul_le_mul_of_nonneg_left e xp.le
    rw [mul_sub,mul_inv_cancel₀ xp.ne'] at w
    nlinarith [mul_nonneg lm (sub_nonneg.mpr ho.2)]
  have d : ∀ x ∈ Icc 1 y, 0 < x := fun _ hx => zero_lt_one.trans_le hx.1
  refine monotoneOn_of_deriv_nonneg (convex_Icc 1 y)
    (fun x hx => (gap_d M (d x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (gap_d M (d x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    ?_ (left_mem_Icc.mpr large) (right_mem_Icc.mpr large) large
  intro x hx
  have ho := interior_subset hx
  have xp := d x ho
  rw [(gap_d M xp).deriv]
  have e := log_le_log (pow_pos xp 2) ((pow_le_pow_left₀ xp.le ho.2 2).trans hb)
  rw [log_pow] at e
  norm_num at e
  nlinarith [log_le_sub_one_of_pos xp,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr ho.1)]

end Recomb
#print axioms Recomb.reverse_point
