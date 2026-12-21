import Prefix

/-! Selector gap for the actual averaged array of probabilities. -/
noncomputable section
open Finset Real
namespace Recomb
variable {I V Y : Type} [Fintype I] [Fintype V] [Fintype Y] [DecidableEq V]
  (K : Law I) (f : I → V → V) {p : (V → Y) → ℝ}

def averaged (p : (V → Y) → ℝ) (x : V → Y) := ∑ r, K.p r * blockLaw (f r) p x
def cost (p : (V → Y) → ℝ) :=
  ∑ r, K.p r * KL (blockLaw (f r) p) (averaged K f p)

theorem prob_average (hp : Prob p) : Prob (averaged K f p) := by
  constructor
  · exact fun i => sum_nonneg fun r _ => mul_nonneg (K.pos _).le ((prob_block (f r) hp).nn i)
  unfold averaged
  rw [sum_comm]
  simp only [← mul_sum,(prob_block _ hp).sum,mul_one,K.total]

theorem average_ac (hp : Prob p) (r : I) (x : V → Y) (h : averaged K f p x = 0) :
    blockLaw (f r) p x = 0 := by
  have e : K.p r * blockLaw (f r) p x ≤ averaged K f p x :=
    single_le_sum (s:=univ) (f:=fun a => K.p a * blockLaw (f a) p x)
      (fun a _ => mul_nonneg (K.pos _).le ((prob_block (f a) hp).nn x)) (mem_univ r)
  exact le_antisymm (nonpos_of_mul_nonpos_right (e.trans h.le) (K.pos r)) ((prob_block _ hp).nn x)

theorem weighted_hd (hp : Prob p) (r : I) :
    K.p r * HD (averaged K f p) (blockLaw (f r) p) ^ 2 ≤ cost K f p := by
  have e (a : I) : HD (averaged K f p) (blockLaw (f a) p) ^ 2 ≤
      KL (blockLaw (f a) p) (averaged K f p) := by
    rw [hd_symm,hd_sq]
    exact entropy_lower (prob_block _ hp) (prob_average _ _ hp) (average_ac K f hp a)
  refine le_trans (mul_le_mul_of_nonneg_left (e r) (K.pos _).le) ?_
  unfold cost
  exact single_le_sum (f := fun a => K.p a * KL (blockLaw (f a) p) (averaged K f p))
    (fun a _ => mul_nonneg (K.pos _).le ((sq_nonneg _).trans (e a))) (mem_univ r)

theorem cost_nonneg (hp : Prob p) : 0 ≤ cost K f p := by
  unfold cost; apply sum_nonneg; intro r _
  refine mul_nonneg (K.pos _).le (le_trans ?_
    (entropy_lower (prob_block _ hp) (prob_average _ _ hp) (average_ac K f hp r)))
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem one_error (hp : Prob p) (r : I) :
    HD (averaged K f p) (blockLaw (f r) (averaged K f p)) ≤
    (1 + √(Fintype.card V:ℝ)) * ((√(K.p r))⁻¹ * √(cost K f p)) := by
  let Q := averaged K f p
  let R := blockLaw (f r) p
  have d : HD Q R ≤ (√(K.p r))⁻¹ * √(cost K f p) := by
    rw [le_inv_mul_iff₀ (sqrt_pos.mpr (K.pos r))]
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt (K.pos _).le,sq_sqrt (cost_nonneg K f hp)]
    exact weighted_hd K f hp r
  refine le_trans (hd_triangle _ R _) (le_trans ?_
    (mul_le_mul_of_nonneg_left d (by positivity)))
  rw [add_mul,one_mul]
  apply add_le_add le_rfl
  have l := hd_lipschitz (gather (f r)) (prob_average K f hp) (prob_block (f r) hp)
  change HD (blockLaw (f r) Q) (blockLaw (f r) (blockLaw (f r) p)) ≤ _ at l
  rw [idem hp,hd_symm] at l
  exact l

end Recomb
#print axioms Recomb.prob_average
#print axioms Recomb.average_ac
#print axioms Recomb.weighted_hd
#print axioms Recomb.cost_nonneg
#print axioms Recomb.one_error
