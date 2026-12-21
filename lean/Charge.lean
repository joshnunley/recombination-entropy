import Arrays
import Marginal

/-! The full selector identity in the notation of the contraction theorem. -/
noncomputable section
open Finset Real
namespace Recomb
variable {I V Y Ω : Type} [Fintype I] [Fintype V] [Fintype Y] [DecidableEq V]
  [Fintype Ω] (K : Law I) (f : I → V → V) {p : (V → Y) → ℝ} (L : Law Ω) (X : V → Ω → Y)

theorem array_average :
    array ((L.copies V).joint K) (hide fun r => clone X (f r)) =
      averaged K f (array L X) := by
  funext y
  rw [← cyl_full (array _ _) y,array_cyl,mixture]
  unfold averaged
  exact sum_congr rfl fun r _ => by
    rw [← array_clone,← array_cyl,cyl_full]

theorem array_out : entropy (averaged K f (array L X)) = out K f L X := by
  rw [← array_average,array_ent]; rfl

theorem selector_identity (hp : Prob p) :
    cost K f p = entropy (averaged K f p) univ - ∑ r, K.p r * entropy (blockLaw (f r) p) univ := by
  have e (r : I) : KL (blockLaw (f r) p) (averaged K f p) =
      (∑ x, blockLaw (f r) p x * -log (averaged K f p x)) - entropy (blockLaw (f r) p) univ := by
    simp only [KL,entropy,cyl_full,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases z : blockLaw (f r) p x = 0
    · simp [z]
    rw [log_div z (mt (average_ac K f hp r x) z)]
    ring
  simp only [cost,e,mul_sub,sum_sub_distrib]
  congr 1
  simp only [entropy,cyl_full,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [averaged,sum_mul]; simp only [mul_assoc]

theorem charge {c : ℝ} (control : Controls K f c) :
    total (out K f L X) + cost K f (array L X) ≤ c * total (L.H X) := by
  rw [selector_identity K f (array_prob L X),array_out]
  simp only [← array_clone,array_ent,clone_entropy]
  refine le_trans ?_ (control.bound (L.shannon X) (L.increase X))
  simp only [total,singles,marginal,blockSum]
  linarith

end Recomb
#print axioms Recomb.array_average
#print axioms Recomb.array_out
#print axioms Recomb.selector_identity
#print axioms Recomb.charge
