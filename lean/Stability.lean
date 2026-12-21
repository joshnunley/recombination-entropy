import Selector

/-! Small selector cost forces proximity to a product of marginals. -/
noncomputable section
open Finset Real
namespace Recomb

variable {I V Y : Type} [Fintype I] [Fintype V] [Fintype Y] [DecidableEq V]
  (K : Law I) (f : I → V → V) {p : (V → Y) → ℝ}

def factor (V : Type) [Fintype V] :=
  √(Fintype.card V:ℝ) * (1+√(Fintype.card V:ℝ)) * ∑ r, (√(K.p r))⁻¹

omit [Fintype V] in
theorem separates {c : ℝ} (hc : c < 1) (test : Controls K f c)
    {i j : V} (e : ∀ r, f r i = f r j) : i = j := by
  by_contra h
  have size : ({i,j} : Finset V).card = 2 := by simp [h]
  have used (r : I) : occupied (f r) {i,j} = 1 := by simp [occupied,e r]
  have t := test {i,j} size.ge
  simp only [expect,used,size,Nat.cast_one,Nat.cast_ofNat,mul_one,K.total] at t
  linarith

theorem stable_product {c : ℝ} (hc : c < 1) (test : Controls K f c) (hp : Prob p) :
    HD (averaged K f p) (blockLaw id (averaged K f p)) ≤
      factor K V * √(cost K f p) := by
  classical
  have e : blockLaw id (averaged K f p) = blockLaw (prefixMap f univ) (averaged K f p) := by
    apply relabel (prob_average K f hp)
    intro i j
    simp only [pref_eq,mem_univ,forall_true_left,id_eq]
    exact ⟨fun h r => congrArg (f r) h,separates K f hc test⟩
  rw [e]
  refine le_trans (telescope f (prob_average K f hp) univ) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun r _ => one_error K f hp r) (sqrt_nonneg _)) ?_
  simp only [← mul_sum,← sum_mul,factor,mul_assoc,le_refl]

end Recomb
#print axioms Recomb.separates
#print axioms Recomb.stable_product
