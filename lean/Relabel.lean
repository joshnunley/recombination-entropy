import Patterns

/-! Relabel a partition freely, deleting any unused parents. -/
noncomputable section
open Finset
namespace Recomb
variable {V Y J U : Type} [Fintype V] [Fintype Y] [Fintype J] [Fintype U]
  [DecidableEq V] [DecidableEq J] [DecidableEq U]
  {p : (V → Y) → ℝ}

theorem occupied_product (hp : Prob p) (f : V → J) (y : V → Y) :
    blockLaw f p y = ∏ j ∈ univ.image f, cyl p (part f j) y := by
  rw [← cyl_full (blockLaw f p) y,cyl_block]
  simp only [univ_inter]
  symm
  refine prod_subset (subset_univ _) fun j _ hj => ?_
  have e : part f j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun i hi => hj (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)
  rw [e,cyl_empty hp]

theorem relabel (hp : Prob p) (f : V → J) (g : V → U)
    (same : ∀ x y, f x = f y ↔ g x = g y) :
    blockLaw f p = blockLaw g p := by
  funext y
  rw [occupied_product hp,occupied_product hp]
  have rep (j : J) (h : j ∈ univ.image f) : ∃ x, f x = j := by simpa using h
  let r := fun j h => (rep j h).choose
  have e (j : J) (h : j ∈ univ.image f) : f (r j h) = j := (rep j h).choose_spec
  refine prod_bij (fun j h => g (r j h)) (fun j h => mem_image_of_mem _ (mem_univ _)) ?_ ?_ ?_
  · intro j hj k hk eq
    exact (e j hj).symm.trans (((same _ _).mpr eq).trans (e k hk))
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have hi := mem_image_of_mem f (mem_univ i)
    exact ⟨f i,hi,(same _ _).mp (e _ hi)⟩
  intro j hj
  have v : part f j = part g (g (r j hj)) := by
    ext i; simp [part,← same,e]
  rw [v]

theorem idem (hp : Prob p) (f : V → J) : blockLaw f (blockLaw f p) = blockLaw f p := by
  rw [block_composition]
  exact relabel hp _ _ (by intros; simp)

theorem no_split (p : (V → Y) → ℝ) : blockLaw (fun _ : V => ()) p = p := by
  funext y
  rw [← cyl_full (blockLaw _ p) y,cyl_block]
  simp [part,cyl_full]

end Recomb
#print axioms Recomb.occupied_product
#print axioms Recomb.relabel
#print axioms Recomb.idem
#print axioms Recomb.no_split
