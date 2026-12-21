import CoreSplit
import Mathlib.Data.Finset.Max

/-! A threshold argument for nondecreasing functions attaining their
largest value on one site. This proves the ordered comparison directly,
without a dual or polyhedral bound. -/
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V]

def hit (S T : Finset V) : ℝ := if (S ∩ T).Nonempty then 1 else 0

structure Test (F : (Finset V → ℝ) → ℝ) : Prop where
  add (f g) : F (fun S => f S + g S) = F f + F g
  scale (a : ℝ) (f) : F (fun S => a * f S) = a * F f
  compare (f g) : (∀ S, f S ≤ g S) → f univ = g univ →
    (∀ i, f {i} = g {i}) → F f ≤ F g
  bits (S : Finset V) : 0 ≤ F (hit S)

variable {F : (Finset V → ℝ) → ℝ}

def live (g : Finset V → ℝ) := univ.filter fun i => 0 < g {i}

theorem Test.zero (C : Test F) : F (fun _ => 0) = 0 := by
  simpa using C.scale 0 (fun _ => 0)

theorem Test.layers (C : Test F) (g : Finset V → ℝ) (empty : g ∅ = 0)
    (mono : Monotone g) (k : V) (hk : g {k} = g univ) : 0 ≤ F g := by
  by_cases zero : g univ = 0
  · have h : g = fun _ => 0 := by
      ext S
      exact le_antisymm ((mono (subset_univ S)).trans zero.le)
        (empty.ge.trans (mono (empty_subset _)))
    rw [h,C.zero]
  have hk' : 0 < g {k} := hk.symm ▸ lt_of_le_of_ne
    (empty.ge.trans (mono (empty_subset _))) (Ne.symm zero)
  have kpos : k ∈ live g := by simpa [live]
  obtain ⟨i,hi,hmin⟩ := exists_min_image (live g) (fun j => g {j}) ⟨k,kpos⟩
  let a := g {i}
  have pos : 0 < a := (mem_filter.mp hi).2
  let h (T : Finset V) := max (g T - a) 0
  have m : Monotone h := fun _ _ e => max_le_max (sub_le_sub (mono e) le_rfl) le_rfl
  have less : (live h).card < (live g).card := by
    apply card_lt_card
    constructor
    · intro j hj
      have z : 0 < max (g {j} - a) 0 := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,by
        rw [lt_max_iff] at z; linarith [z.resolve_right (lt_irrefl _)]⟩
    · intro e
      have z : 0 < max (g {i} - a) 0 := (mem_filter.mp (e hi)).2
      simp [a] at z
  have recu : 0 ≤ F h := C.layers h
    (by simp [h,empty,max_eq_right (neg_nonpos.mpr pos.le)]) m k (by simp [h,hk])
  let f (T : Finset V) := a * hit (live g) T + h T
  have exact_at (T : Finset V) (j : V) (hj : j ∈ T) (hj' : j ∈ live g) : f T = g T := by
    have p : (live g ∩ T).Nonempty := ⟨j,mem_inter.mpr ⟨hj',hj⟩⟩
    have e : a ≤ g T := (hmin j hj').trans (mono (singleton_subset_iff.mpr hj))
    simp [f,h,hit,p,max_eq_left (sub_nonneg.mpr e)]
  have bound (T : Finset V) : f T ≤ g T := by
    by_cases p : (live g ∩ T).Nonempty
    · obtain ⟨j,hj⟩ := p
      exact (exact_at T j (mem_inter.mp hj).2 (mem_inter.mp hj).1).le
    simp only [f,h,hit,if_neg p,mul_zero,zero_add]
    exact max_le (sub_le_self _ pos.le) (empty.ge.trans (mono (empty_subset _)))
  refine le_trans ?_ (C.compare f g bound (exact_at _ k (mem_univ _) kpos) ?_)
  · unfold f
    rw [C.add,C.scale]
    exact add_nonneg (mul_nonneg pos.le (C.bits _)) recu
  intro j
  by_cases p : j ∈ live g
  · exact exact_at _ j (mem_singleton_self _) p
  have z : g {j} ≤ 0 := le_of_not_gt fun e => p (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact le_antisymm (bound _) (z.trans (add_nonneg
    (mul_nonneg pos.le (by unfold hit; split <;> simp)) (le_max_right _ _)))
termination_by (live g).card

end Recomb
#print axioms Recomb.Test.layers
