import Fibre
import Mathlib.Data.Fintype.BigOperators

/-! Sample one independent copy for every possible parent label. -/
noncomputable section
open Finset
namespace Recomb.Law
variable {I Ω : Type} [Fintype I] [Fintype Ω]
  (L : Law Ω)

def copies (J : Type) [Fintype J] [DecidableEq J] : Law (J → Ω) where
  p x := ∏ j, L.p (x j)
  pos _ := prod_pos fun _ _ => L.pos _
  total := by rw [← Fintype.prod_sum (fun (_ : J) (u : Ω) => L.p u)]; simp [L.total]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem copies_proj (j : J) (g : Ω → ℝ) :
    (∑ x, (L.copies J).p x * g (x j)) = ∑ u, L.p u * g u := by
  let f := fun (k : J) (u : Ω) => L.p u * if j = k then g u else 1
  have pt (x : J → Ω) : (∏ k, f k (x k)) = (L.copies J).p x * g (x j) := by
    unfold f
    rw [prod_mul_distrib, Fintype.prod_ite_eq j (fun k => g (x k))]
    rfl
  have base (k : J) : (∑ u, f k u) = if j = k then ∑ u, L.p u * g u else 1 := by
    by_cases e : j = k <;> simp [f,e,L.total]
  simp only [← pt,← Fintype.prod_sum f,base]
  simp

def joint (K : Law I) : Law (I × Ω) where
  p x := K.p x.1 * L.p x.2
  pos _ := mul_pos (K.pos _) (L.pos _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,L.total,K.total]

theorem split (K : Law I) (g : I × Ω → ℝ) :
    ∑ x, (L.joint K).p x * g x = ∑ r, K.p r * ∑ u, L.p u * g (r,u) := by
  simp only [joint,Fintype.sum_prod_type,mul_sum,mul_assoc]

end Recomb.Law
#print axioms Recomb.Law.copies_proj
#print axioms Recomb.Law.split
