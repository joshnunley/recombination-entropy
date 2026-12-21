import Collision

/-! Profile comparison under one independent split. A split may
also occur with a specified probability in [0,1]. -/
noncomputable section
open Finset
namespace Recomb
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]
  {K : Law I} {f : I → V → J} {c q : ℝ} {z : Finset V → ℝ}

omit [Fintype V] in
theorem Profile.block (p : Profile z q) (S U : Finset V) :
    (∑ A ∈ S.powerset, sign A * z A * (if A ⊆ U then 1 else 0)) ≤
      q * (((S ∩ U).card:ℝ) - hit S U) := by
  have e : S.powerset.filter (fun A => A ⊆ U) = (S ∩ U).powerset := by
    ext; simp [subset_inter_iff]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,e,hit]
  by_cases hs : 2 ≤ (S ∩ U).card
  · rw [if_pos (card_pos.mp (by omega))]
    exact p _ hs
  have a : (∑ A ∈ (S ∩ U).powerset, sign A * z A) = 0 := by
    apply sum_eq_zero
    intro A h
    have := card_le_card (mem_powerset.mp h)
    simp [sign,show ¬2 ≤ A.card by omega]
  rw [a]
  rcases (S ∩ U).eq_empty_or_nonempty with e'|h
  · simp [e']
  have n := card_pos.mpr h
  simp [h,show (S ∩ U).card = 1 by omega]

theorem Profile.branch (p : Profile z q) (g : V → J) (S : Finset V) :
    (∑ A ∈ S.powerset, sign A * z A * together g A) ≤ q * (S.card - (occupied g S:ℝ)) := by
  have h := sum_le_sum (s := univ) fun j _ => p.block S (part g j)
  simp only [← mul_sum,← block_alt] at h
  rw [sum_comm,sum_comm (s:=univ)] at h
  rw [← uses g S]
  simpa only [← mul_sum,together] using h

theorem Profile.step (p : Profile z q) (hq : 0 ≤ q) (h : Controls K f c) :
    Profile (fun A => z A * chance K f A) (q*c) := by
  intro S hs
  refine le_trans ?_ (show q * ((S.card:ℝ) - expect K f S) ≤ q*c*(S.card-1:ℝ)
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h _ hs) hq)
  have w := sum_le_sum (s := univ) fun r _ =>
    mul_le_mul_of_nonneg_left (p.branch (f r) S) (K.pos r).le
  simp only [mul_sum,mul_left_comm (K.p _) q] at w
  rw [sum_comm] at w
  simp only [mul_left_comm (K.p _) (sign _ * z _),← mul_sum,mul_sub,
    sum_sub_distrib,← sum_mul,K.total,one_mul] at w
  simpa only [chance,expect,mul_assoc,mul_sub] using w

end Recomb
#print axioms Recomb.Profile.block
#print axioms Recomb.Profile.branch
#print axioms Recomb.Profile.step
