import Collision

/-! Occupancy of a fixed leaf distribution. Independent placements
use the very same copy construction as the probabilistic model. -/
noncomputable section
open Finset
namespace Recomb
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  (L : Law J)

def occupiedMean (n : ℕ) := ∑ j, (1 - (1-L.p j)^n)

theorem avoidance (S : Finset V) (j : J) :
    (∑ u, (L.copies V).p u * (1 - hit S (part u j))) = (1-L.p j)^S.card := by
  let g (i : V) (k : J) := L.p k * if i ∈ S → k ≠ j then (1:ℝ) else 0
  have a (u : V → J) : (L.copies V).p u * (1 - hit S (part u j)) = ∏ i, g i (u i) := by
    simp only [Law.copies,g,prod_mul_distrib,prod_boole,mem_univ,forall_true_left]
    have h : (∀ i ∈ S, u i ≠ j) ↔ ¬ (S ∩ part u j).Nonempty := by simp [Finset.Nonempty,part]
    unfold hit; by_cases b : (S ∩ part u j).Nonempty <;> simp [h,b]
  have b (i : V) : (∑ k, g i k) = if i ∈ S then 1-L.p j else 1 := by
    by_cases h : i ∈ S
    · have e (k : J) : g i k = L.p k - if k = j then L.p k else 0 := by
        by_cases s : k = j <;> simp [g,h,s]
      simp only [e,sum_sub_distrib,L.total,if_pos h]; simp
    simp [g,h,L.total]
  simp only [a,← Fintype.prod_sum g,b,prod_ite,filter_mem_eq_inter,univ_inter,prod_const,
    one_pow,mul_one]

theorem iid (S : Finset V) :
    expect (L.copies V) id S = occupiedMean L S.card := by
  simp only [expect,id_eq,← hits,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have a := avoidance L S j
  simp only [mul_sub,mul_one,sum_sub_distrib,(L.copies V).total] at a
  linarith

end Recomb
#print axioms Recomb.avoidance
#print axioms Recomb.iid
