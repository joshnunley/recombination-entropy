import Charge

/-! The restricted maximum acts on the actual marginal without
requiring a second alphabet or smaller type of sites. -/
noncomputable section
open Finset
namespace Recomb
variable {V I Ω Y : Type} [DecidableEq V] [Fintype I] [Fintype Ω]
  (D : Finset V)

def separate (f : V → V) (i : V) : V ⊕ V :=
  if i ∈ D then Sum.inl (f i) else Sum.inr i

theorem count_sep (f : V → V) (S : Finset V) :
    occupied (separate D f) S = occupied f (S ∩ D) + (S \ D).card := by
  have e : S.image (separate D f) =
      ((S ∩ D).image f).image Sum.inl ∪ (S \ D).image Sum.inr := by
    ext a
    simp only [mem_image,mem_union,mem_inter,mem_sdiff]
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i ∈ D
      · exact Or.inl ⟨f i,⟨i,⟨hi,h⟩,rfl⟩,by simp [separate,h]⟩
      exact Or.inr ⟨i,⟨hi,h⟩,by simp [separate,h]⟩
    rintro (⟨_,⟨i,⟨hi,h⟩,rfl⟩,rfl⟩ | ⟨i,⟨hi,h⟩,rfl⟩) <;>
      exact ⟨i,hi,by simp [separate,h]⟩
  unfold occupied
  rw [e,card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective]
  simp [disjoint_left]

def Local (K : Law I) (f : I → V → V) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ S : Finset V, S ⊆ D → 2 ≤ S.card →
    (S.card:ℝ) - expect K f S ≤ c * (S.card - 1 : ℝ)

variable {D} {K : Law I} {f : I → V → V} {c : ℝ}
theorem Local.extend (h : Local D K f c) : Controls K (fun r => separate D (f r)) c := by
  intro S hs
  have e : expect K (fun r => separate D (f r)) S = expect K f (S ∩ D) + (S \ D).card := by
    simp only [expect,count_sep,Nat.cast_add,mul_add,sum_add_distrib,← sum_mul,K.total,one_mul]
  have eq : (S.card:ℝ) = (S ∩ D).card + ((S \ D).card : ℝ) := by
    exact_mod_cast (card_inter_add_card_sdiff S D).symm
  rw [e,show (S.card:ℝ) - _ = (S ∩ D).card - expect K f (S ∩ D) by linarith]
  by_cases t : 2 ≤ (S ∩ D).card
  · exact le_trans (h.2 _ inter_subset_right t) (mul_le_mul_of_nonneg_left
      (sub_le_sub (by exact_mod_cast card_le_card inter_subset_left) le_rfl) h.1)
  have z : expect K f (S ∩ D) = (S ∩ D).card := by
    rcases (S ∩ D).eq_empty_or_nonempty with e'|p
    · simp [e',expect,occupied]
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (S ∩ D).card = 1 by
      have := card_pos.mpr p; omega)
    simp [hi,expect,occupied,K.total]
  rw [z,sub_self]
  have : 2 ≤ (S.card:ℝ) := by exact_mod_cast hs
  exact mul_nonneg h.1 (by linarith)

end Recomb
#print axioms Recomb.count_sep
#print axioms Recomb.Local.extend
