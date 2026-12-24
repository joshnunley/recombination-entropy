import Halves

/-! Successive refinement of partitions. Each block of the current partition is
refined by its own independent partition. On word laws this composes the
updates, and the probability that a set stays in one block multiplies. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Refine each block `B` of `P` by the partition `c B`. -/
def refine (P : Partition V) (c : Finset V → Partition V) : Partition V :=
  P.bind fun B _ => (c B).restrict (subset_univ B)

theorem sum_refine {M : Type} [AddCommMonoid M] (P : Partition V) (c : Finset V → Partition V)
    (g : Finset V → M) (z : g ∅ = 0) :
    ∑ X ∈ (refine P c).parts, g X = ∑ B ∈ P.parts, ∑ D ∈ (c B).parts, g (D ∩ B) := by
  have a := Finpartition.sum_combine (I := P.parts.attach)
    (fun B : P.parts => (c B.1).restrict (subset_univ B.1)) P.supIndep.attach g
  have b (B : P.parts) : ∑ X ∈ ((c B.1).restrict (subset_univ B.1)).parts, g X =
      ∑ D ∈ (c B.1).parts, g (D ∩ B.1) := Finpartition.sum_restrict _ _ g z
  simp only [b] at a
  exact a.trans (sum_attach P.parts fun B => ∑ D ∈ (c B).parts, g (D ∩ B))

theorem prod_refine {M : Type} [CommMonoid M] (P : Partition V) (c : Finset V → Partition V)
    (g : Finset V → M) (z : g ∅ = 1) :
    ∏ X ∈ (refine P c).parts, g X = ∏ B ∈ P.parts, ∏ D ∈ (c B).parts, g (D ∩ B) :=
  sum_refine (M := Additive M) P c g z

/-- One when `A` lies in a single block, for nonempty `A`. -/
def inside (P : Partition V) (A : Finset V) : ℝ := ∑ B ∈ P.parts, if A ⊆ B then 1 else 0

/-- Probability `b_A` that `A` lies in a single block. -/
def joined (w : Partition V → ℝ) (A : Finset V) : ℝ := ∑ P, w P * inside P A

theorem inside_eq (P : Partition V) {A : Finset V} (hA : A.Nonempty) :
    inside P A = if ∃ B ∈ P.parts, A ⊆ B then 1 else 0 := by
  unfold inside
  split_ifs with h
  · obtain ⟨B,hB,sub⟩ := h
    rw [sum_eq_single_of_mem B hB,if_pos sub]
    intro C hC ne
    refine if_neg fun s => ne ?_
    obtain ⟨i,hi⟩ := hA
    exact P.eq_of_mem_parts hC hB (s hi) (sub hi)
  · push Not at h
    exact sum_eq_zero fun B hB => if_neg (h B hB)

theorem joined_eq (w : Partition V → ℝ) {A : Finset V} (hA : A.Nonempty) :
    joined w A = ∑ P : Partition V with ∃ B ∈ P.parts, A ⊆ B, w P := by
  unfold joined
  simp only [inside_eq _ hA,mul_ite,mul_one,mul_zero]
  rw [sum_filter]

theorem inside_bounds (P : Partition V) {A : Finset V} (hA : A.Nonempty) :
    0 ≤ inside P A ∧ inside P A ≤ 1 := by
  rw [inside_eq P hA]
  split_ifs <;> norm_num

theorem joined_bounds {w : Partition V → ℝ} (hw : Prob w) {A : Finset V} (hA : A.Nonempty) :
    0 ≤ joined w A ∧ joined w A ≤ 1 := by
  constructor
  · exact sum_nonneg fun P _ => mul_nonneg (hw.nn P) (inside_bounds P hA).1
  · rw [← hw.sum]
    exact sum_le_sum fun P _ => mul_le_of_le_one_right (hw.nn P) (inside_bounds P hA).2

theorem inside_single (P : Partition V) (i : V) : inside P {i} = 1 := by
  rw [inside_eq P (singleton_nonempty i),if_pos]
  exact ⟨P.part i,P.part_mem.mpr (mem_univ i),singleton_subset_iff.mpr (P.mem_part (mem_univ i))⟩

theorem joined_single {w : Partition V → ℝ} (hw : Prob w) (i : V) : joined w {i} = 1 := by
  simp only [joined,inside_single,mul_one,hw.sum]

theorem inside_refine (P : Partition V) (c : Finset V → Partition V) {A : Finset V}
    (hA : A.Nonempty) : inside (refine P c) A =
      ∑ B ∈ P.parts, if A ⊆ B then inside (c B) A else 0 := by
  unfold inside
  rw [sum_refine P c (fun X => if A ⊆ X then (1 : ℝ) else 0)
    (if_neg fun h => hA.ne_empty (subset_empty.mp h))]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : A ⊆ B
  · rw [if_pos h]
    refine sum_congr rfl fun D _ => ?_
    simp only [subset_inter_iff,h,and_true]
  · rw [if_neg h]
    refine sum_eq_zero fun D _ => if_neg fun s => h (s.trans inter_subset_right)

/-- The partition with a single block. -/
def whole [Nonempty V] : Partition V := Finpartition.indiscrete univ_nonempty.ne_empty

theorem whole_parts [Nonempty V] : (whole : Partition V).parts = {univ} := rfl

theorem inside_whole [Nonempty V] (A : Finset V) : inside whole A = 1 := by
  rw [inside,whole_parts,sum_singleton,if_pos (subset_univ A)]

/-- Refine a partition of law `u` by independent partitions of law `w`. -/
def comp (u w : Partition V → ℝ) (R : Partition V) : ℝ :=
  ∑ P, ∑ c : Finset V → Partition V, if refine P c = R then u P * ∏ B, w (c B) else 0

theorem comp_expect (u w : Partition V → ℝ) (F : Partition V → ℝ) :
    ∑ R, comp u w R * F R = ∑ P, u P * ∑ c : Finset V → Partition V, (∏ B, w (c B)) * F (refine P c) := by
  unfold comp
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq univ (refine P c),if_pos (mem_univ _)]
  ring

theorem choice_prod {w : Partition V → ℝ} (hw : Prob w) (T : Finset (Finset V))
    (g : Finset V → Partition V → ℝ) :
    ∑ c : Finset V → Partition V, (∏ B, w (c B)) * ∏ B ∈ T, g B (c B) =
      ∏ B ∈ T, ∑ C, w C * g B C := by
  have e (c : Finset V → Partition V) : (∏ B, w (c B)) * ∏ B ∈ T, g B (c B) =
      ∏ B, w (c B) * if B ∈ T then g B (c B) else 1 := by
    rw [prod_mul_distrib,Fintype.prod_ite_mem]
  simp only [e]
  rw [← Fintype.prod_sum fun B C => w C * if B ∈ T then g B C else 1]
  have f (B : Finset V) : ∑ C, w C * (if B ∈ T then g B C else 1) =
      if B ∈ T then ∑ C, w C * g B C else 1 := by
    split_ifs
    · rfl
    · simp [hw.sum]
  simp only [f]
  rw [Fintype.prod_ite_mem]

theorem choice_one {w : Partition V → ℝ} (hw : Prob w) (B : Finset V) (g : Partition V → ℝ) :
    ∑ c : Finset V → Partition V, (∏ B, w (c B)) * g (c B) = ∑ C, w C * g C := by
  have h := choice_prod hw {B} fun _ => g
  simpa only [prod_singleton] using h

theorem choice_total {w : Partition V → ℝ} (hw : Prob w) :
    ∑ c : Finset V → Partition V, ∏ B, w (c B) = 1 := by
  have h := choice_prod hw ∅ fun _ _ => 1
  simpa using h

theorem prob_comp {u w : Partition V → ℝ} (hu : Prob u) (hw : Prob w) : Prob (comp u w) := by
  constructor
  · exact fun R => sum_nonneg fun P _ => sum_nonneg fun c _ =>
      ite_nonneg (mul_nonneg (hu.nn P) (prod_nonneg fun B _ => hw.nn _)) le_rfl
  · have h := comp_expect u w fun _ => 1
    simp only [mul_one,choice_total hw,hu.sum] at h
    exact h

/-- Once separated, sets are not reunited. Until then each refinement gives an
independent chance. -/
theorem joined_comp (u : Partition V → ℝ) {w : Partition V → ℝ} (hw : Prob w) {A : Finset V}
    (hA : A.Nonempty) : joined (comp u w) A = joined u A * joined w A := by
  unfold joined
  rw [comp_expect u w fun R => inside R A,sum_mul]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_assoc]
  congr 1
  simp only [inside_refine P _ hA,mul_sum]
  rw [sum_comm,← mul_sum]
  change _ = inside P A * joined w A
  rw [inside,sum_mul]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : A ⊆ B
  · simp only [if_pos h,one_mul]
    exact choice_one hw B fun C => inside C A
  · simp [if_neg h]

variable {Y : V → Type} [∀ i, Fintype (Y i)] {p : (∀ i, Y i) → ℝ}

theorem split_refine (hp : Prob p) (P : Partition V) (c : Finset V → Partition V) (y : ∀ i, Y i) :
    splitLaw (refine P c) p y = ∏ B ∈ P.parts, ∏ D ∈ (c B).parts, marg p (D ∩ B) y :=
  prod_refine P c (fun X => marg p X y) (marg_empty hp y)

/-- Restriction commutes with the refinement, so the updates compose. -/
theorem recomb_comp (u : Partition V → ℝ) {w : Partition V → ℝ} (hw : Prob w) (hp : Prob p) :
    recomb (comp u w) p = recomb u (recomb w p) := by
  funext y
  unfold recomb
  rw [comp_expect u w fun R => splitLaw R p y]
  refine sum_congr rfl fun P _ => congrArg (u P * ·) ?_
  simp only [split_refine hp]
  rw [choice_prod hw P.parts fun B C => ∏ D ∈ C.parts, marg p (D ∩ B) y]
  refine prod_congr rfl fun B _ => ?_
  have m := marg_recomb (w := w) hp B y
  simp only [inter_comm B] at m
  exact m.symm

end Recomb
#print axioms Recomb.sum_refine
#print axioms Recomb.inside_eq
#print axioms Recomb.joined_eq
#print axioms Recomb.choice_prod
#print axioms Recomb.prob_comp
#print axioms Recomb.joined_comp
#print axioms Recomb.recomb_comp
