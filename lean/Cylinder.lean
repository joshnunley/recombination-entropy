import Contraction

/-! Subset cylinders for a fixed query y, including absent words. -/
noncomputable section
open Finset
namespace Recomb
variable {I Ω Y V J : Type} [Fintype V] [Fintype Ω] [Fintype I] [Fintype J]
  [DecidableEq V] [DecidableEq J]

def kernel (K : Law I) (f : I → V → J) (p : Finset V → ℝ) (S : Finset V) :=
  ∑ r, K.p r * ∏ j, p (S ∩ part (f r) j)

theorem clone_atom (L : Law Ω) (X : V → Ω → Y) (f : V → J) (S : Finset V) (y : V → Y) :
    (L.copies J).atValue (clone X f) S y = ∏ j, L.atValue X (S ∩ part f j) y := by
  classical
  unfold Law.atValue
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  have e : (∀ i ∈ S, y i = clone X f i x) ↔
      ∀ j, ∀ i ∈ S ∩ part f j, y i = X i (x j) := by
    simp only [part,mem_inter,mem_filter,mem_univ,true_and,clone]
    constructor
    · rintro h _ i ⟨hi,rfl⟩; exact h i hi
    · exact fun h i hi => h _ i ⟨hi,rfl⟩
  by_cases h : ∀ i ∈ S, y i = clone X f i x
  · rw [if_pos h]
    exact prod_congr rfl fun j _ => (if_pos ((e.mp h) j)).symm
  rw [if_neg h]
  obtain ⟨j,hj⟩ := not_forall.mp (mt e.mpr h)
  exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm

theorem kernel_atom (K : Law I) (f : I → V → J) (L : Law Ω) (X : V → Ω → Y) (y : V → Y) :
    (fun S => ((L.copies J).joint K).atValue (hide (fun r => clone X (f r))) S y) =
    kernel K f (fun T => L.atValue X T y) := by
  funext S; simp only [mixture,clone_atom,kernel]

end Recomb
#print axioms Recomb.clone_atom
#print axioms Recomb.kernel_atom
