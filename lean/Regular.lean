import Restricted

/-! Remove exactly the dependence among the irregular sites. -/
noncomputable section
open Finset Real
namespace Recomb
variable {V Y I : Type} [DecidableEq V] [Fintype V] [Fintype Y] [Fintype I]
  (D : Finset V) {p : (V → Y) → ℝ}

theorem remove (hp : Prob p) :
    KL p (attachTo D p (blockLaw id p)) = total (entropy p) - onSet D (entropy p) := by
  have e (y : V → Y) :
      p y * log (p y / attachTo D p (blockLaw id p) y) =
      (∑ i ∈ Dᶜ, p y * -log (cyl p {i} y)) + p y * -log (cyl p D y) -
        p y * -log (cyl p univ y) := by
    by_cases z : p y = 0
    · simp [z]
    have pos : 0 < p y := lt_of_le_of_ne (hp.nn y) (Ne.symm z)
    have a (S : Finset V) : 0 < cyl p S y := pos.trans_le (cyl_ge hp _ y)
    have b : 0 < ∏ i ∈ Dᶜ, cyl p {i} y := prod_pos fun i _ => a _
    rw [attach_value,prod_cyl _ hp,log_div z (mul_pos (a D) b).ne',
      log_mul (a D).ne' b.ne',Real.log_prod (fun i _ => (a _).ne'),cyl_full,
      ← mul_sum,sum_neg_distrib]
    ring
  simp only [KL,e,sum_sub_distrib,sum_add_distrib]
  rw [sum_comm]
  unfold total onSet singles
  rw [← sum_add_sum_compl D (fun i => entropy p {i})]
  unfold entropy; ring

variable (K : Law I) (f : I → V → V)

def coefficient (V : Type) [Fintype V] (ε : ℝ) :=
  4 * (factor K V)^2 * (2+(Fintype.card V:ℝ)*log ε⁻¹)

theorem residual {c ε : ℝ} (hc : c < 1) (t : Controls K f c) (hp : Prob p)
    (lo : 0 < ε) (hi : ε ≤ 1) (floor : Floor p D ε) :
    total (entropy (averaged K f p)) - onSet D (entropy (averaged K f p)) ≤
      coefficient K V ε * cost K f p := by
  let Q := averaged K f p
  have hQ := prob_average K f hp
  have hρ := prob_push (prob_ind hQ (prob_block id hQ)) (paste D)
  have le : 1 ≤ (ε⁻¹)^Fintype.card V := one_le_pow₀ (one_le_inv₀ lo |>.mpr hi)
  rw [← remove D hQ]
  refine le_trans (entropy_upper hQ hρ le (floor_dom hQ lo hi (floor_avg K f hp floor))) ?_
  have d := le_trans (regular_hd D hQ)
    (mul_le_mul_of_nonneg_left (stable_product K f hc t hp) (by norm_num : (0:ℝ) ≤ 2))
  have s := pow_le_pow_left₀ (hd_pos _ _) d 2
  rw [hd_sq,mul_pow,mul_pow,sq_sqrt (cost_nonneg K f hp)] at s
  have b := mul_le_mul_of_nonneg_left s (add_nonneg (by norm_num : (0:ℝ) ≤ 2) (log_nonneg le))
  rw [log_pow] at b ⊢
  unfold coefficient
  convert b using 1 <;> first | rfl | ring

end Recomb
#print axioms Recomb.remove
#print axioms Recomb.residual
