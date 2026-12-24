import Hide

/-! Independent randomization of the letters. Each site replaces its hidden
letter by a random observation from which the letter can be read back. Total
correlations before and after the update and the information about the
partition do not change. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {E Y : V → Type} [∀ i, Fintype (E i)]
  [∀ i, Fintype (Y i)]

/-- One kernel per site, applied independently. -/
def noisy (k : ∀ i, E i → Y i → ℝ) (q : (∀ i, E i) → ℝ) (y : ∀ i, Y i) : ℝ :=
  ∑ e, q e * ∏ i, k i (e i) (y i)

def decode (d : ∀ i, Y i → E i) (y : ∀ i, Y i) (i : V) : E i := d i (y i)

/-- The letters occurring under `q` can be read back from the observations. -/
def Reads (k : ∀ i, E i → Y i → ℝ) (d : ∀ i, Y i → E i) (q : (∀ i, E i) → ℝ) : Prop :=
  ∀ e, q e ≠ 0 → ∀ i y, k i (e i) y ≠ 0 → d i y = e i

variable {k : ∀ i, E i → Y i → ℝ} {d : ∀ i, Y i → E i} {q r : (∀ i, E i) → ℝ}

theorem prob_noisy (hk : ∀ i e, Prob (k i e)) (hq : Prob q) : Prob (noisy k q) := by
  classical
  constructor
  · exact fun y => sum_nonneg fun e _ => mul_nonneg (hq.nn e) (prod_nonneg fun i _ => (hk i _).nn _)
  · unfold noisy
    rw [sum_comm]
    have one (e : ∀ i, E i) : ∑ y : ∀ i, Y i, ∏ i, k i (e i) (y i) = 1 := by
      rw [← Fintype.prod_sum fun i a => k i (e i) a]
      simp [(hk _ _).sum]
    simp only [← mul_sum,one,mul_one,hq.sum]

theorem marg_noisy (hk : ∀ i e, Prob (k i e)) (read : Reads k d q) (S : Finset V)
    (y : ∀ i, Y i) : marg (noisy k q) S y =
      marg q S (decode d y) * ∏ i ∈ S, k i (d i (y i)) (y i) := by
  classical
  have inner (e : ∀ i, E i) : ∑ x : ∀ i, Y i, (if ∀ i ∈ S, y i = x i then ∏ i, k i (e i) (x i) else 0) =
      ∏ i ∈ S, k i (e i) (y i) := by
    let g (i : V) (a : Y i) : ℝ := if i ∈ S → y i = a then k i (e i) a else 0
    have t (x : ∀ i, Y i) : (if ∀ i ∈ S, y i = x i then ∏ i, k i (e i) (x i) else 0) =
        ∏ i, g i (x i) := by
      by_cases h : ∀ i ∈ S, y i = x i
      · rw [if_pos h]
        exact prod_congr rfl fun i _ => (if_pos (h i)).symm
      · rw [if_neg h]
        push Not at h
        obtain ⟨i,hi,ne⟩ := h
        exact (prod_eq_zero (mem_univ i) (if_neg fun f => ne (f hi))).symm
    simp only [t]
    rw [← Fintype.prod_sum g,← prod_subset (subset_univ S)]
    · refine prod_congr rfl fun i hi => ?_
      simp [g,hi]
    · intro i _ hi
      simp [g,hi,(hk i _).sum]
  unfold marg noisy
  have swap (x : ∀ i, Y i) : (if ∀ i ∈ S, y i = x i then ∑ e, q e * ∏ i, k i (e i) (x i) else 0) =
      ∑ e, q e * if ∀ i ∈ S, y i = x i then ∏ i, k i (e i) (x i) else 0 := by
    split_ifs <;> simp
  simp only [swap]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum,inner]
  by_cases z : q e = 0
  · simp [z]
  split_ifs with h
  · refine congrArg (q e * ·) (prod_congr rfl fun i hi => ?_)
    rw [← h i hi]
    rfl
  · push Not at h
    obtain ⟨i,hi,ne⟩ := h
    have v : k i (e i) (y i) = 0 := by
      by_contra no
      exact ne (read e z i (y i) no)
    rw [prod_eq_zero hi v,mul_zero,zero_mul]

theorem marg_support {S : Finset V} {e : ∀ i, E i} (h : marg q S e ≠ 0) :
    ∃ x, q x ≠ 0 ∧ ∀ i ∈ S, e i = x i := by
  classical
  unfold marg at h
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases c : ∀ i ∈ S, e i = x i
  · rw [if_pos c] at hx
    exact ⟨x,hx,c⟩
  · rw [if_neg c] at hx
    exact (hx rfl).elim

theorem Reads.split (read : Reads k d q) (P : Partition V) :
    Reads k d (splitLaw P q) := by
  intro e he i y hy
  have h := prod_ne_zero_iff.mp he (P.part i) (P.part_mem.mpr (mem_univ i))
  obtain ⟨x,hx,eq⟩ := marg_support h
  have ei := eq i (P.mem_part (mem_univ i))
  rw [ei] at hy ⊢
  exact read x hx i y hy

theorem noisy_value (hk : ∀ i e, Prob (k i e)) (read : Reads k d q) (y : ∀ i, Y i) :
    noisy k q y = q (decode d y) * ∏ i, k i (d i (y i)) (y i) := by
  rw [← marg_univ (noisy k q),marg_noisy hk read,marg_univ]

/-- Copying blocks commutes with the randomization. -/
theorem split_noisy (hk : ∀ i e, Prob (k i e)) (read : Reads k d q)
    (P : Partition V) : splitLaw P (noisy k q) = noisy k (splitLaw P q) := by
  funext y
  rw [noisy_value hk (read.split P)]
  simp only [splitLaw,marg_noisy hk read,prod_mul_distrib]
  congr 1
  have h := prod_biUnion (s := P.parts) (t := id) (f := fun i => k i (d i (y i)) (y i))
    P.disjoint
  rw [P.biUnion_parts] at h
  exact h.symm

theorem recomb_noisy (hk : ∀ i e, Prob (k i e)) (read : Reads k d q)
    (w : Partition V → ℝ) : recomb w (noisy k q) = noisy k (recomb w q) := by
  funext y
  unfold recomb
  simp only [split_noisy hk read]
  unfold noisy
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun P _ => by ring

/-- Averages of functions of the hidden letters. -/
theorem noisy_average (hk : ∀ i e, Prob (k i e)) (read : Reads k d q) (g : (∀ i, E i) → ℝ) :
    ∑ y, noisy k q y * g (decode d y) = ∑ e, q e * g e := by
  classical
  unfold noisy
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases z : q e = 0
  · simp [z]
  have t (y : ∀ i, Y i) : q e * (∏ i, k i (e i) (y i)) * g (decode d y) =
      q e * g e * ∏ i, k i (e i) (y i) := by
    by_cases h : ∏ i, k i (e i) (y i) = 0
    · simp [h]
    · have a : decode d y = e := funext fun i => read e z i (y i) (prod_ne_zero_iff.mp h i (mem_univ i))
      rw [a]
      ring
  simp only [t]
  rw [← mul_sum,← Fintype.prod_sum fun i a => k i (e i) a]
  simp [(hk _ _).sum]

theorem kl_noisy (hk : ∀ i e, Prob (k i e)) (read : Reads k d q)
    {a : (∀ i, Y i) → ℝ} (ha : ∀ y, a y = r (decode d y) * ∏ i, k i (d i (y i)) (y i)) :
    KL (noisy k q) a = KL q r := by
  unfold KL
  rw [← noisy_average hk read fun e => log (q e / r e)]
  refine sum_congr rfl fun y _ => ?_
  by_cases z : ∏ i, k i (d i (y i)) (y i) = 0
  · rw [noisy_value hk read,z]
    simp
  · conv_lhs => rw [ha]
    rw [noisy_value hk read,mul_div_mul_right _ _ z]

theorem tc_noisy (hk : ∀ i e, Prob (k i e)) (read : Reads k d q) :
    TC (noisy k q) = TC q := by
  refine kl_noisy hk read fun y => ?_
  simp only [prodLaw,marg_noisy hk read,prod_mul_distrib,prod_singleton]

/-- Letters occurring after the update can still be read back. -/
theorem Reads.recomb (read : Reads k d q) (w : Partition V → ℝ) :
    Reads k d (recomb w q) := by
  intro e he
  obtain ⟨P,_,hP⟩ := exists_ne_zero_of_sum_ne_zero he
  exact read.split P e (right_ne_zero_of_mul hP)

theorem tc_recomb_noisy (hk : ∀ i e, Prob (k i e)) (read : Reads k d q)
    (w : Partition V → ℝ) : TC (recomb w (noisy k q)) = TC (recomb w q) := by
  rw [recomb_noisy hk read]
  exact tc_noisy hk (read.recomb w)

theorem hidden_noisy (hk : ∀ i e, Prob (k i e)) (read : Reads k d q)
    (w : Partition V → ℝ) : hiddenCost w (noisy k q) = hiddenCost w q := by
  unfold hiddenCost
  refine sum_congr rfl fun P _ => congrArg (w P * ·) ?_
  rw [split_noisy hk read,recomb_noisy hk read]
  exact kl_noisy hk (read.split P) (noisy_value hk (read.recomb w))

end Recomb
#print axioms Recomb.marg_noisy
#print axioms Recomb.split_noisy
#print axioms Recomb.tc_noisy
#print axioms Recomb.tc_recomb_noisy
#print axioms Recomb.hidden_noisy
