import Alternating
import Sharp

/-! Inclusion-exclusion in the actual sharp test. On nonempty
sets together is the indicator of one common parent. -/
noncomputable section
open Finset
namespace Recomb
variable {V J I : Type} [Fintype V] [Fintype J] [Fintype I]
  [DecidableEq V] [DecidableEq J]

def together (f : V → J) (A : Finset V) : ℝ := ∑ j, if A ⊆ part f j then 1 else 0
def chance (K : Law I) (f : I → V → J) (A : Finset V) :=
  ∑ r, K.p r * together (f r) A


theorem withSite (f : V → J) {A : Finset V} {i : V} (hi : i ∈ A) :
    together f A = if ∀ k ∈ A, f k = f i then 1 else 0 := by
  unfold together
  rw [sum_eq_single (f i)]
  · simp [part,Finset.subset_iff]
  · intro j _ hj
    exact if_neg fun sub => hj (mem_filter.mp (sub hi)).2.symm
  · simp

theorem uses (f : V → J) (S : Finset V) :
    (∑ A ∈ S.powerset, sign A * together f A) = S.card - (occupied f S : ℝ) := by
  have sizes : (∑ j, ((S ∩ part f j).card : ℝ)) = S.card := by
    have e (j : J) : ((S ∩ part f j).card : ℝ) = ∑ i ∈ S, if f i = j then 1 else 0 := by
      have t : S ∩ part f j = S.filter (fun i => f i = j) := by ext; simp [part]
      simp [t]
    simp only [e]
    rw [sum_comm]; simp
  simp only [together,mul_sum]
  rw [sum_comm]
  simp only [block_alt,sum_sub_distrib,sizes,hits]

theorem collision (K : Law I) (f : I → V → J) (S : Finset V) :
    (∑ A ∈ S.powerset, sign A * chance K f A) = S.card - expect K f S := by
  simp only [chance,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (sign _) (K.p _),← mul_sum,uses,mul_sub,sum_sub_distrib,
    ← sum_mul,K.total,one_mul,expect]

def Profile (z : Finset V → ℝ) (q : ℝ) :=
  ∀ S : Finset V, 2 ≤ S.card →
    (∑ A ∈ S.powerset, sign A * z A) ≤ q * (S.card - 1 : ℝ)

theorem profile (K : Law I) (f : I → V → J) (q : ℝ) :
    Universal K f q ↔ Profile (chance K f) q := by
  simp only [sharp,Controls,Profile,collision]

end Recomb
#print axioms Recomb.withSite
#print axioms Recomb.uses
#print axioms Recomb.collision
#print axioms Recomb.profile
