import Surplus

/-! Inclusion-exclusion for repeated uses within one block. -/
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [DecidableEq V]

def sign (A : Finset V) : ℝ := if 2 ≤ A.card then (-1 : ℝ)^A.card else 0

theorem alt (S : Finset V) :
    (∑ A ∈ S.powerset, sign A) = S.card - (if S.Nonempty then 1 else 0 : ℝ) := by
  have one : (∑ A ∈ S.powerset, if A.card = 1 then (1:ℝ) else 0) = S.card := by
    rw [← sum_filter]
    have e : S.powerset.filter (fun A => A.card = 1) = S.image fun i => {i} := by
      ext A
      simp only [mem_filter,mem_powerset,card_eq_one,mem_image]
      constructor
      · rintro ⟨h,i,rfl⟩; exact ⟨i,singleton_subset_iff.mp h,rfl⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨singleton_subset_iff.mpr hi,i,rfl⟩
    rw [e,sum_image (by intro x _ y _; simp)]
    simp
  have emp : (∑ A ∈ S.powerset, if A = ∅ then (1:ℝ) else 0) = 1 := by simp
  have all : (∑ A ∈ S.powerset, (-1:ℝ)^A.card) = if S = ∅ then 1 else 0 := by
    by_cases h : S = ∅
    · simp [h]
    simpa [h,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))] using
      (prod_add (fun _ : V => (-1:ℝ)) (fun _ => 1) S).symm
  have pt (A : Finset V) : sign A = (-1:ℝ)^A.card + (if A.card = 1 then 1 else 0)
      - (if A = ∅ then 1 else 0) := by
    by_cases h : A = ∅
    · simp [sign,h]
    by_cases h1 : A.card = 1
    · simp [sign,h,h1]
    have a := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    simp [sign,h,h1,show 2 ≤ A.card by omega]
  simp only [pt,sum_sub_distrib,sum_add_distrib,one,emp,all]
  by_cases h : S = ∅
  · simp [h]
  simp [h,nonempty_iff_ne_empty.mpr h]

theorem block_alt (S U : Finset V) :
    (∑ A ∈ S.powerset, sign A * (if A ⊆ U then 1 else 0)) =
    ((S ∩ U).card : ℝ) - hit S U := by
  have e : S.powerset.filter (fun A => A ⊆ U) = (S ∩ U).powerset := by
    ext; simp [subset_inter_iff]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,e,alt,hit]

end Recomb
#print axioms Recomb.alt
#print axioms Recomb.block_alt
