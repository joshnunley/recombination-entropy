import Subset

/-! Charge the dependence carried by an arbitrary subset of sites. -/
noncomputable section
open Finset
namespace Recomb
variable {V I Ω Y : Type} [DecidableEq V] [Fintype I] [Fintype Ω]
  (D : Finset V) (K : Law I) (f : I → V → V) (L : Law Ω) (X : V → Ω → Y)

def mask (i : V) (u : Ω) := if i ∈ D then some (X i u) else none

theorem mask_H (S : Finset V) : L.H (mask D X) S = L.H X (S ∩ D) := by
  have e (u : Ω) : Law.cell (mask D X) S u = Law.cell X (S ∩ D) u := by
    ext v
    simp only [Law.obs,mem_inter]
    constructor
    · exact fun h i hi => by simpa [mask,hi.2] using h i hi.1
    intro h i hi
    by_cases a : i ∈ D
    · simp [mask,a,h i ⟨hi,a⟩]
    simp [mask,a]
  simp only [Law.H,Law.mass,e]

variable [Fintype V]

def onSet (h : Finset V → ℝ) := (∑ i ∈ D, h {i}) - h D

theorem mask_total : total (L.H (mask D X)) = onSet D (L.H X) := by
  have e (i : V) : L.H (mask D X) {i} = if i ∈ D then L.H X {i} else 0 := by
    rw [mask_H]
    by_cases h : i ∈ D
    · rw [if_pos h,inter_eq_left.mpr (singleton_subset_iff.mpr h)]
    rw [if_neg h,singleton_inter_of_notMem h,(L.shannon X).empty]
  simp only [total,singles,e,← sum_filter,filter_mem_eq_inter,univ_inter,onSet]
  rw [mask_H,univ_inter]

theorem masked_blocks : blockSum K (fun r => separate D (f r)) (L.H (mask D X)) =
    blockSum K f (L.H (mask D X)) := by
  unfold blockSum
  refine sum_congr rfl fun r _ => congrArg (K.p r * ·) ?_
  have a (j : V) : part (separate D (f r)) (Sum.inl j) ∩ D = part (f r) j ∩ D := by
    ext i; simp only [part,mem_inter,mem_filter,mem_univ,true_and]; by_cases h : i ∈ D <;> simp [separate,h]
  have b (j : V) : part (separate D (f r)) (Sum.inr j) ∩ D = ∅ := by
    ext i; simp only [part,mem_inter,mem_filter,mem_univ,true_and]; by_cases h : i ∈ D <;> simp [separate,h]
  simp only [Fintype.sum_sum_type,mask_H,a,b,(L.shannon X).empty,sum_const_zero,add_zero]

theorem restricted {c : ℝ} (h : Local D K f c) :
    onSet D (out K f L X) ≤ c * onSet D (L.H X) := by
  have gap : blockSum K f (L.H (mask D X)) ≤ out K f L X D := by
    have e := concavity K (L.copies V) (fun r => clone X (f r)) D
    have t (r : I) : (L.copies V).H (clone X (f r)) D =
        ∑ j, L.H (mask D X) (part (f r) j) := by
      have a := mask_H D (L.copies V) (clone X (f r)) univ
      rw [univ_inter] at a
      rw [← a]
      exact clone_entropy L (mask D X) (f r)
    simpa only [t,out,blockSum] using e
  have m := h.extend.bound (L.shannon (mask D X)) (L.increase (mask D X))
  rw [masked_blocks,mask_total] at m
  have e := mask_total D L X
  rw [total,mask_H,univ_inter] at e
  simp only [onSet,marginal] at *
  linarith

end Recomb
#print axioms Recomb.mask_H
#print axioms Recomb.mask_total
#print axioms Recomb.masked_blocks
#print axioms Recomb.restricted
