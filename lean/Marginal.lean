import Attach

/-! Regular sites and the exact multiplicative constant. -/
noncomputable section
open Finset Real
namespace Recomb
variable {I V Y : Type} [Fintype I] [Fintype V] [Fintype Y] [DecidableEq V]
  {p : (V → Y) → ℝ}

theorem cyl_ge (hp : Prob p) (D : Finset V) (y : V → Y) : p y ≤ cyl p D y := by
  classical
  rw [← cyl_full p y]
  unfold cyl
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i h; rw [if_pos fun i _ => h i (mem_univ _)]
  split
  · exact hp.nn _
  exact le_rfl

def Floor (p : (V → Y) → ℝ) (D : Finset V) (ε : ℝ) :=
  ∀ i ∈ Dᶜ, ∀ y, 0 < cyl p {i} y → ε ≤ cyl p {i} y

variable (K : Law I) (f : I → V → V)

theorem floor_avg (hp : Prob p) {D : Finset V} {ε : ℝ} (h : Floor p D ε) :
    Floor (averaged K f p) D ε := by
  classical
  intro i hi y
  have one (r : I) : cyl (blockLaw (f r) p) {i} y = cyl p {i} y := by
    rw [cyl_block,prod_eq_single (f r i)]
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr (by simp [part]))]
    · intro j _ hj
      have e : {i} ∩ part (f r) j = ∅ := by ext; simp [part,hj.symm]
      rw [e,cyl_empty hp]
    · simp
  have e : cyl (averaged K f p) {i} y = ∑ r, K.p r * cyl (blockLaw (f r) p) {i} y := by
    simp only [cyl,averaged,mul_sum,mul_ite,mul_zero]
    rw [sum_comm (s := (univ : Finset I))]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp_all only [sum_const_zero]
  simp only [e,one,← sum_mul,K.total,one_mul]
  exact h i hi y

theorem floor_dom (hp : Prob p) {D : Finset V} {ε : ℝ} (lo : 0 < ε) (hi : ε ≤ 1)
    (h : Floor p D ε) (y : V → Y) :
    p y ≤ (ε⁻¹)^Fintype.card V * attachTo D p (blockLaw id p) y := by
  rcases (hp.nn y).eq_or_lt with hz|pos
  · have r := prob_push (prob_ind hp (prob_block id hp)) (paste D)
    rw [← hz]
    exact mul_nonneg (by positivity) (r.nn y)
  have a := (cyl_ge hp D y)
  have e : ε ^ Fintype.card V ≤ ∏ i ∈ Dᶜ, cyl p {i} y := by
    refine le_trans (pow_le_pow_of_le_one lo.le hi (card_le_univ Dᶜ)) ?_
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => lo.le) fun i hi' => h i hi' y (pos.trans_le (cyl_ge hp _ y))
  rw [attach_value,prod_cyl _ hp,inv_pow,le_inv_mul_iff₀ (pow_pos lo _),mul_comm]
  exact mul_le_mul a e (pow_pos lo _).le ((hp.nn _).trans a)

end Recomb
#print axioms Recomb.cyl_ge
#print axioms Recomb.floor_avg
#print axioms Recomb.floor_dom
