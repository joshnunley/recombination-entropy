import Layers

/-! Direct form of the normal-minorant argument. Conditioning
annuls one additional singleton. Its complementary contribution admits
the preceding threshold comparison. -/
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V]
  {F : (Finset V → ℝ) → ℝ}

theorem Test.polymatroid (C : Test F) (h : Finset V → ℝ) (sub : Submod h)
    (inc : Monotone h) : 0 ≤ F h := by
  by_cases pos : (live h).Nonempty
  · obtain ⟨i,hi⟩ := pos
    have step (S : Finset V) : condAt h i S ≤ h S := by
      have a := sub.pair {i} S
      rw [singleton_union] at a
      have e := inc (empty_subset ({i} ∩ S))
      rw [sub.empty] at e
      unfold condAt
      linarith
    have less : (live (condAt h i)).card < (live h).card := by
      apply card_lt_card
      constructor
      · exact fun j hj => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 (step _)⟩
      intro e
      have z : 0 < condAt h i {i} := (mem_filter.mp (e hi)).2
      simp [condAt] at z
    have a := C.polymatroid (condAt h i) (condition sub i) (conditioning inc i)
    have b := C.layers (overlap h i) (by simp [overlap,condAt,sub.empty])
      (information sub inc i) i (by simp [overlap,condAt])
    have eq : (fun S => condAt h i S + overlap h i S) = h := by
      funext S; simp [overlap]
    rw [← eq,C.add]
    exact add_nonneg a b
  have z (S : Finset V) : h S = 0 := by
    induction S using Finset.induction_on with
    | empty => exact sub.empty
    | @insert i S hi ih =>
      have non : h {i} ≤ 0 := le_of_not_gt (fun e => pos ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
      have m := sub.pair {i} S
      rw [singleton_union] at m
      exact le_antisymm (by linarith [inc (empty_subset ({i} ∩ S)),sub.empty])
        (sub.empty.ge.trans (inc (empty_subset _)))
  rw [show h = fun _ => 0 from funext z,C.zero]
termination_by (live h).card

end Recomb
#print axioms Recomb.Test.polymatroid
