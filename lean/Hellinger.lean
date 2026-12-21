import Divergence
import Mathlib.Data.Fintype.BigOperators

/-! Affinity and Hellinger distance on finite, possibly sparse laws. -/
noncomputable section
open Real Finset
namespace Recomb
variable {X Y : Type} [Fintype X] [Fintype Y]
def HD (p q : X → ℝ) := √(H2 p q)
def affinity (p q : X → ℝ) := ∑ i, √(p i) * √(q i)

theorem hd_symm (p q : X → ℝ) : HD p q = HD q p := by
  unfold HD H2
  exact congrArg Real.sqrt (sum_congr rfl fun i _ => by ring)

theorem hd_sq (p q : X → ℝ) : HD p q ^ 2 = H2 p q :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem hd_pos (p q : X → ℝ) : 0 ≤ HD p q := sqrt_nonneg _

theorem hd_triangle (p q r : X → ℝ) : HD p r ≤ HD p q + HD q r := by
  let a (i : X) := √(p i)-√(q i)
  let b (i : X) := √(q i)-√(r i)
  have c : (∑ i, a i*b i) ≤ HD p q * HD q r := by
    apply le_of_sq_le_sq _ (mul_nonneg (hd_pos _ _) (hd_pos _ _))
    rw [mul_pow,hd_sq,hd_sq]
    exact sum_mul_sq_le_sq_mul_sq univ a b
  have e : H2 p r = H2 p q + 2 * (∑ i, a i*b i) + H2 q r := by
    simp only [H2,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold a b; ring
  rw [HD,sqrt_le_iff]
  exact ⟨add_nonneg (hd_pos _ _) (hd_pos _ _),by rw [e]; nlinarith [hd_sq p q,hd_sq q r]⟩

variable {p q : X → ℝ}

theorem hd_aff (hp : Prob p) (hq : Prob q) : H2 p q = 2 - 2 * affinity p q := by
  have e (i : X) : (√(p i) - √(q i))^2 = p i + q i - 2 * (√(p i) * √(q i)) := by
    nlinarith [sq_sqrt (hp.nn i),sq_sqrt (hq.nn i)]
  simp only [H2,e,sum_sub_distrib,sum_add_distrib,hp.sum,hq.sum,← mul_sum,affinity]
  norm_num

open scoped Classical in
def push (g : X → Y) (p : X → ℝ) (y : Y) := ∑ i, if g i = y then p i else 0

theorem prob_push (hp : Prob p) (g : X → Y) : Prob (push g p) := by
  classical
  constructor
  · intro i
    exact sum_nonneg fun j _ => ite_nonneg (hp.nn j) le_rfl
  unfold push
  rw [sum_comm]
  simpa using hp.sum

theorem hd_push (hp : Prob p) (hq : Prob q) (g : X → Y) :
    HD (push g p) (push g q) ≤ HD p q := by
  classical
  apply sqrt_le_sqrt
  rw [hd_aff hp hq,hd_aff (prob_push hp g) (prob_push hq g)]
  suffices affinity p q ≤ affinity (push g p) (push g q) by linarith
  have e : affinity p q = ∑ y, ∑ i, if g i = y then √(p i)*√(q i) else 0 := by
    rw [sum_comm]; simp [affinity]
  rw [e]
  unfold affinity
  refine sum_le_sum fun y _ => ?_
  simp only [push,← sum_filter]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (sum_nonneg fun i _ => hp.nn i),sq_sqrt (sum_nonneg fun i _ => hq.nn i)]
  simpa only [sq_sqrt (hp.nn _),sq_sqrt (hq.nn _)] using
    sum_mul_sq_le_sq_mul_sq (univ.filter fun i => g i = y) (fun i => √(p i)) (fun i => √(q i))

end Recomb
#print axioms Recomb.hd_symm
#print axioms Recomb.hd_sq
#print axioms Recomb.hd_pos
#print axioms Recomb.hd_triangle
#print axioms Recomb.hd_aff
#print axioms Recomb.prob_push
#print axioms Recomb.hd_push
