import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Normalized submodularity. -/
noncomputable section
open Finset
namespace Recomb

variable {V : Type} [DecidableEq V]

structure Submod (h : Finset V → ℝ) : Prop where
  empty : h ∅ = 0
  pair (s t : Finset V) : h (s ∪ t) + h (s ∩ t) ≤ h s + h t

variable {h : Finset V → ℝ}

def condAt (h : Finset V → ℝ) (i : V) (T : Finset V) := h (insert i T) - h {i}

def overlap (h : Finset V → ℝ) (i : V) (T : Finset V) := h T - condAt h i T

theorem condition (sub : Submod h) (i : V) : Submod (condAt h i) := by
  constructor
  · simp [condAt]
  · intro S T
    have step := sub.pair (insert i S) (insert i T)
    have a : insert i S ∪ insert i T = insert i (S ∪ T) := by
      ext j; by_cases e : j = i <;> simp [e]
    have b : insert i S ∩ insert i T = insert i (S ∩ T) := by
      ext j; by_cases e : j = i <;> simp [e]
    rw [a,b] at step
    unfold condAt
    linarith

theorem conditioning (inc : Monotone h) (i : V) : Monotone (condAt h i) :=
  fun _ _ le => sub_le_sub (inc (insert_subset_insert i le)) le_rfl

theorem information (sub : Submod h) (inc : Monotone h) (i : V) : Monotone (overlap h i) := by
  intro S T st
  by_cases hi : i ∈ S
  · simp [overlap,condAt,insert_eq_of_mem hi,insert_eq_of_mem (st hi)]
  have a := sub.pair (insert i S) T
  rw [insert_union,union_eq_right.mpr st] at a
  by_cases ht : i ∈ T
  · unfold overlap condAt
    rw [insert_eq_of_mem ht]
    linarith [inc (subset_insert i S)]
  have e : insert i S ∩ T = S := by
    ext j; by_cases q : j = i
    · simp [q,ht,hi]
    simp only [mem_inter,mem_insert,q,false_or]
    exact ⟨And.left, fun hj => ⟨hj,st hj⟩⟩
  rw [e] at a
  unfold overlap condAt
  linarith

end Recomb
#print axioms Recomb.condition
#print axioms Recomb.information
