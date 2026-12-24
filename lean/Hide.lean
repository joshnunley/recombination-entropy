import Balance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The information kept about the partition, equation (4). A word of mass a
is a common part of every split law, and only the remainder carries
information. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb

/-- Entropy of a probability vector. -/
def HE {X : Type} [Fintype X] (w : X → ℝ) : ℝ := ∑ x, w x * -log (w x)

theorem he_nonneg {X : Type} [Fintype X] {w : X → ℝ} (hw : Prob w) : 0 ≤ HE w :=
  sum_nonneg fun x _ => mul_nonneg (hw.nn x) (neg_nonneg.mpr (log_nonpos (hw.nn x)
    ((single_le_sum (fun y _ => hw.nn y) (mem_univ x)).trans hw.sum.le)))

/-- Only the part of the mass that is not common is charged. -/
theorem common_part {a b w Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 < w) (hw' : w ≤ 1)
    (hQ : a + w * b ≤ Q) : (a + b) * log ((a + b) / Q) ≤ b * -log w := by
  have right : 0 ≤ b * -log w := mul_nonneg hb (neg_nonneg.mpr (log_nonpos hw.le hw'))
  rcases (add_nonneg ha hb).eq_or_lt with z|pos
  · rw [← z,zero_mul]
    exact right
  have low : 0 < a + w * b := by
    rcases ha.eq_or_lt with z|p
    · subst z
      simp only [zero_add] at pos ⊢
      exact mul_pos hw pos
    · exact add_pos_of_pos_of_nonneg p (mul_nonneg hw.le hb)
  have conc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hw)
    (div_nonneg ha pos.le) (div_nonneg hb pos.le) (by rw [← add_div,div_self pos.ne'])
  simp only [smul_eq_mul,mul_one,log_one,mul_zero,zero_add] at conc
  have e : a / (a + b) + b / (a + b) * w = (a + w * b) / (a + b) := by ring
  rw [e] at conc
  have m := mul_le_mul_of_nonneg_left conc pos.le
  have s : (a + b) * (b / (a + b) * log w) = b * log w := by field_simp
  rw [s,log_div low.ne' pos.ne'] at m
  have le : log ((a + b) / Q) ≤ log (a + b) - log (a + w * b) := by
    rw [log_div pos.ne' (low.trans_le hQ).ne']
    exact sub_le_sub_left (log_le_log low hQ) _
  have k := mul_le_mul_of_nonneg_left le pos.le
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  {p : (∀ i, Y i) → ℝ} {w : Partition V → ℝ}

theorem prob_le_one {X : Type} [Fintype X] {w : X → ℝ} (hw : Prob w) (x : X) : w x ≤ 1 :=
  (single_le_sum (fun y _ => hw.nn y) (mem_univ x)).trans hw.sum.le

theorem split_ge (hp : Prob p) (P : Partition V) (z : ∀ i, Y i) :
    p z ^ Fintype.card V ≤ splitLaw P p z := by
  calc
    _ ≤ p z ^ P.parts.card := pow_le_pow_of_le_one (hp.nn z) (prob_le_one hp z)
      (P.card_parts_le_card.trans_eq card_univ)
    _ = ∏ _B ∈ P.parts, p z := by rw [prod_const]
    _ ≤ _ := prod_le_prod (fun _ _ => hp.nn z) fun B _ => marg_ge hp B z

/-- The information in the output about the partition is at most the chance
that some parent differs from `z`, times the entropy of the partition. -/
theorem hidden_le (hw : Prob w) (hp : Prob p) (z : ∀ i, Y i) :
    hiddenCost w p ≤ (1 - p z ^ Fintype.card V) * HE w := by
  classical
  let a (y : ∀ i, Y i) : ℝ := if y = z then p z ^ Fintype.card V else 0
  have ha (y) : 0 ≤ a y := by
    unfold a
    split_ifs
    · exact pow_nonneg (hp.nn z) _
    · exact le_rfl
  have hb (P : Partition V) (y) : 0 ≤ splitLaw P p y - a y := by
    unfold a
    split_ifs with h
    · subst h
      exact sub_nonneg.mpr (split_ge hp P y)
    · rw [sub_zero]
      exact (prob_split hp P).nn y
  have mix (y) : recomb w p y = a y + ∑ P, w P * (splitLaw P p y - a y) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.sum,one_mul]
    unfold recomb
    ring
  have row (P : Partition V) : w P * KL (splitLaw P p) (recomb w p) ≤
      (1 - p z ^ Fintype.card V) * (w P * -log (w P)) := by
    rcases (hw.nn P).eq_or_lt with e|pos
    · simp [← e]
    have t : KL (splitLaw P p) (recomb w p) ≤ ∑ y, (splitLaw P p y - a y) * -log (w P) := by
      refine sum_le_sum fun y _ => ?_
      have k := common_part (ha y) (hb P y) pos (prob_le_one hw P) (Q := recomb w p y) (by
        rw [mix]
        exact add_le_add le_rfl (single_le_sum (f := fun P => w P * (splitLaw P p y - a y))
          (fun R _ => mul_nonneg (hw.nn R) (hb R y)) (mem_univ P)))
      rwa [add_sub_cancel] at k
    rw [← sum_mul,sum_sub_distrib,(prob_split hp P).sum] at t
    have s : ∑ y, a y = p z ^ Fintype.card V := by simp [a]
    rw [s] at t
    calc
      _ ≤ w P * ((1 - p z ^ Fintype.card V) * -log (w P)) := mul_le_mul_of_nonneg_left t pos.le
      _ = _ := by ring
  unfold hiddenCost HE
  rw [mul_sum]
  exact sum_le_sum fun P _ => row P

/-- Both bounds of (4), with `u` the mass off the common word. -/
theorem hidden_bounds (hw : Prob w) (hp : Prob p) (z : ∀ i, Y i) :
    0 ≤ hiddenCost w p ∧ hiddenCost w p ≤ (1 - p z ^ Fintype.card V) * HE w ∧
      (1 - p z ^ Fintype.card V) * HE w ≤ Fintype.card V * (1 - p z) * HE w :=
  ⟨hidden_nonneg hw hp,hidden_le hw hp z,mul_le_mul_of_nonneg_right
    (power_loss (hp.nn z) (prob_le_one hp z) _) (he_nonneg hw)⟩

end Recomb
#print axioms Recomb.common_part
#print axioms Recomb.split_ge
#print axioms Recomb.hidden_le
#print axioms Recomb.hidden_bounds
