import Quantitative
import Mathlib.Order.Partition.Finpartition

/-! Partitions as families of blocks. A choice of one site per block turns a
partition into the parent labels of the earlier modules. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Partition (V : Type) [Fintype V] [DecidableEq V] := Finpartition (univ : Finset V)

/-- The number of blocks meeting `S`. -/
def meets (P : Partition V) (S : Finset V) : ℕ :=
  (P.parts.filter fun B => (B ∩ S).Nonempty).card

/-- A site chosen from the block of `i`. -/
def rep (P : Partition V) (i : V) : V :=
  Classical.choose (P.part_nonempty.mpr (mem_univ i))

theorem rep_mem (P : Partition V) (i : V) : rep P i ∈ P.part i :=
  Classical.choose_spec (P.part_nonempty.mpr (mem_univ i))

theorem rep_eq (P : Partition V) (i j : V) : rep P i = rep P j ↔ P.part i = P.part j := by
  constructor
  · intro h
    exact P.eq_of_mem_parts (P.part_mem.mpr (mem_univ i)) (P.part_mem.mpr (mem_univ j))
      (rep_mem P i) (h ▸ rep_mem P j)
  · have e (A B : Finset V) (a : A.Nonempty) (b : B.Nonempty) (h : A = B) :
        Classical.choose a = Classical.choose b := by subst h; rfl
    exact e _ _ _ _

theorem rep_part (P : Partition V) {B : Finset V} (hB : B ∈ P.parts) {i : V} (hi : i ∈ B) :
    part (rep P) (rep P i) = B := by
  ext j
  rw [part,mem_filter,rep_eq,P.part_eq_of_mem hB hi,P.part_eq_iff_mem hB]
  simp

theorem prod_rep {M : Type} [CommMonoid M] (P : Partition V) (g : Finset V → M) :
    ∏ j ∈ univ.image (rep P), g (part (rep P) j) = ∏ B ∈ P.parts, g B := by
  have own (i : V) : part (rep P) (rep P i) = P.part i :=
    rep_part P (P.part_mem.mpr (mem_univ i)) (P.mem_part (mem_univ i))
  refine prod_bij (fun j _ => part (rep P) j) ?_ ?_ ?_ fun _ _ => rfl
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    rw [own]
    exact P.part_mem.mpr (mem_univ i)
  · intro j hj k hk e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hk
    rw [own,own] at e
    exact (rep_eq P i l).mpr e
  · intro B hB
    obtain ⟨i,hi⟩ := P.nonempty_of_mem_parts hB
    exact ⟨rep P i,mem_image_of_mem _ (mem_univ i),rep_part P hB hi⟩

theorem occupied_rep (P : Partition V) (S : Finset V) : occupied (rep P) S = meets P S := by
  have own (i : V) : part (rep P) (rep P i) = P.part i :=
    rep_part P (P.part_mem.mpr (mem_univ i)) (P.mem_part (mem_univ i))
  refine card_bij (fun j _ => part (rep P) j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [own]
    exact mem_filter.mpr ⟨P.part_mem.mpr (mem_univ i),i,mem_inter.mpr ⟨P.mem_part (mem_univ i),hi⟩⟩
  · intro j hj k hk e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hk
    rw [own,own] at e
    exact (rep_eq P i l).mpr e
  · intro B hB
    obtain ⟨hB,i,hi⟩ := mem_filter.mp hB
    exact ⟨rep P i,mem_image_of_mem _ (mem_inter.mp hi).2,rep_part P hB (mem_inter.mp hi).1⟩

theorem meets_le (P : Partition V) (S : Finset V) : meets P S ≤ S.card := by
  rw [← occupied_rep]
  exact card_image_le

section support
variable {X : Type} [Fintype X] {w : X → ℝ}

theorem sum_pos_part (hw : ∀ x, 0 ≤ w x) (g : X → ℝ) :
    ∑ x : {x // 0 < w x}, w x * g x = ∑ x, w x * g x := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun x hx => ?_)
    fun _ => rfl
  have z : w x = 0 := le_antisymm (not_lt.mp fun h => hx ⟨⟨x,h⟩,rfl⟩) (hw x)
  rw [z,zero_mul]

/-- Discard the outcomes of probability zero. -/
def lawOn (w : X → ℝ) (hw : Prob w) : Law {x // 0 < w x} where
  p x := w x
  pos x := x.2
  total := by simpa [hw.sum] using sum_pos_part hw.nn fun _ => 1

end support

/-- Expected number of blocks meeting `S`. -/
def meanMeets (w : Partition V → ℝ) (S : Finset V) : ℝ := ∑ P, w P * meets P S

theorem expect_rep {w : Partition V → ℝ} (hw : Prob w) (S : Finset V) :
    expect (lawOn w hw) (fun P => rep P.1) S = meanMeets w S := by
  simp only [expect,occupied_rep]
  exact sum_pos_part hw.nn fun P => (meets P S : ℝ)

end Recomb
#print axioms Recomb.rep_eq
#print axioms Recomb.prod_rep
#print axioms Recomb.occupied_rep
#print axioms Recomb.expect_rep
