import Reverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! KL versus squared Hellinger distance. Arrays may have zeros. -/
noncomputable section
open Finset Real
namespace Recomb

theorem atom_upper {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : 1 ≤ M) (h : p ≤ M*q) :
    p*log (p/q) - p + q ≤ (2+log M)*(√p-√q)^2 := by
  rcases hq.eq_or_lt with zero|pos
  · subst q
    rw [mul_zero] at h; simp [le_antisymm h hp]
  let y := √(p/q)
  have eq : y^2 = p/q := sq_sqrt (div_nonneg hp pos.le)
  have hb : y^2 ≤ M := by rw [eq]; exact (div_le_iff₀ pos).mpr h
  have hs : √p = y * √q := by
    rw [show y = √p / √q from Real.sqrt_div hp _,div_mul_cancel₀ _ (sqrt_pos.mpr pos).ne']
  have a := mul_le_mul_of_nonneg_right (reverse_point hm (sqrt_nonneg _) hb) pos.le
  have b : y^2 * q = p := by rw [eq,div_mul_cancel₀ _ pos.ne']
  rw [hs,← sub_one_mul,mul_pow,sq_sqrt pos.le,← eq,log_pow]
  norm_num
  rw [← b]
  linarith only [a]

theorem atom_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ac : q = 0 → p = 0) :
    (√p-√q)^2 ≤ p*log (p/q) - p + q := by
  rcases hp.eq_or_lt with zero|pos
  · subst p; simp [sq_sqrt hq]
  have hq' := lt_of_le_of_ne hq (fun e => pos.ne' (ac e.symm))
  have u := sqrt_pos.mpr pos
  have v := sqrt_pos.mpr hq'
  have h := log_le_sub_one_of_pos (div_pos v u)
  rw [log_div v.ne' u.ne',log_sqrt hq,log_sqrt pos.le] at h
  have b := mul_le_mul_of_nonneg_left h (sq_nonneg √p)
  have e : √p ^ 2 * (√q / √p) = √p * √q := by field_simp
  rw [mul_sub,mul_sub,e,sq_sqrt pos.le] at b
  rw [log_div pos.ne' hq'.ne']
  linarith [sq_sqrt hq,sq_sqrt pos.le]

variable {X : Type} [Fintype X] {p q : X → ℝ}

structure Prob (p : X → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

def KL (p q : X → ℝ) := ∑ i, p i * log (p i / q i)
def H2 (p q : X → ℝ) := ∑ i, (√(p i) - √(q i))^2

theorem entropy_upper (hp : Prob p) (hq : Prob q) {M : ℝ} (hm : 1 ≤ M)
    (h : ∀ i, p i ≤ M*q i) : KL p q ≤ (2+log M)*H2 p q := by
  have d := sum_le_sum (s := univ) fun i _ => atom_upper (hp.nn i) (hq.nn i) hm (h i)
  simpa only [KL,H2,sum_add_distrib,sum_sub_distrib,hp.sum,hq.sum,sub_add_cancel,← mul_sum] using d

theorem entropy_lower (hp : Prob p) (hq : Prob q)
    (h : ∀ i, q i = 0 → p i = 0) : H2 p q ≤ KL p q := by
  have d := sum_le_sum (s := univ) fun i _ => atom_lower (hp.nn i) (hq.nn i) (h i)
  simpa only [KL,H2,sum_add_distrib,sum_sub_distrib,hp.sum,hq.sum,sub_add_cancel] using d

end Recomb
#print axioms Recomb.atom_upper
#print axioms Recomb.atom_lower
#print axioms Recomb.entropy_upper
#print axioms Recomb.entropy_lower
