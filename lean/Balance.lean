import Words
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The exact entropy balance of one update on word laws, equation (3). -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  {p : (∀ i, Y i) → ℝ} {w : Partition V → ℝ}

theorem prob_split (hp : Prob p) (P : Partition V) : Prob (splitLaw P p) := by
  have h := prob_block (rep P) (prob_tag hp)
  rw [block_tag hp] at h
  refine ⟨fun y => ?_,?_⟩
  · have := h.nn (labeled y)
    rwa [tag_at] at this
  · have := h.sum
    rw [sum_range fun z hz => tag_off _ hz] at this
    simpa only [tag_at] using this

theorem prob_recomb (hw : Prob w) (hp : Prob p) : Prob (recomb w p) := by
  constructor
  · exact fun y => sum_nonneg fun P _ => mul_nonneg (hw.nn P) ((prob_split hp P).nn y)
  · unfold recomb
    rw [sum_comm]
    simp only [← mul_sum,(prob_split hp _).sum,mul_one,hw.sum]

theorem marg_empty (hp : Prob p) (y : ∀ i, Y i) : marg p ∅ y = 1 := by
  rw [← cyl_tag,cyl_empty (prob_tag hp)]

theorem marg_univ (p : (∀ i, Y i) → ℝ) (y : ∀ i, Y i) : marg p univ y = p y := by
  rw [← cyl_tag,cyl_full,tag_at]

theorem marg_nonneg (hp : Prob p) (S : Finset V) (y : ∀ i, Y i) : 0 ≤ marg p S y := by
  classical
  exact sum_nonneg fun x _ => ite_nonneg (hp.nn x) le_rfl

theorem marg_ge (hp : Prob p) (S : Finset V) (y : ∀ i, Y i) : p y ≤ marg p S y := by
  rw [← cyl_tag,← tag_at p y]
  exact cyl_ge (prob_tag hp) S _

/-- Marginals of a split law. -/
theorem marg_split (hp : Prob p) (P : Partition V) (S : Finset V) (y : ∀ i, Y i) :
    marg (splitLaw P p) S y = ∏ B ∈ P.parts, marg p (S ∩ B) y := by
  rw [← cyl_tag,← block_tag hp,cyl_block,← prod_rep P fun B => marg p (S ∩ B) y]
  simp only [cyl_tag]
  symm
  refine prod_subset (subset_univ _) fun j _ hj => ?_
  have e : part (rep P) j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => hj ?_
    exact mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩
  rw [e,inter_empty,marg_empty hp]

theorem marg_mix (w : Partition V → ℝ) (p : (∀ i, Y i) → ℝ) (S : Finset V) (y : ∀ i, Y i) :
    marg (recomb w p) S y = ∑ P, w P * marg (splitLaw P p) S y := by
  classical
  unfold marg recomb
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem marg_recomb (hp : Prob p) (S : Finset V) (y : ∀ i, Y i) :
    marg (recomb w p) S y = ∑ P, w P * ∏ B ∈ P.parts, marg p (S ∩ B) y := by
  simp only [marg_mix,marg_split hp]

theorem marg_block (hp : Prob p) (P : Partition V) {B : Finset V} (hB : B ∈ P.parts)
    (y : ∀ i, Y i) : marg (splitLaw P p) B y = marg p B y := by
  rw [marg_split hp,prod_eq_single_of_mem B hB,inter_self]
  intro C hC ne
  have e : B ∩ C = ∅ := disjoint_iff_inter_eq_empty.mp (P.disjoint hB hC ne.symm)
  rw [e,marg_empty hp]

/-- One-site marginals are preserved with the partition fixed. -/
theorem marg_site (hp : Prob p) (P : Partition V) (i : V) (y : ∀ i, Y i) :
    marg (splitLaw P p) {i} y = marg p {i} y := by
  rw [marg_split hp,prod_eq_single_of_mem (P.part i) (P.part_mem.mpr (mem_univ i)),
    inter_eq_left.mpr (singleton_subset_iff.mpr (P.mem_part (mem_univ i)))]
  intro C hC ne
  rw [singleton_inter_of_notMem fun h => ne (P.part_eq_of_mem hC h).symm,marg_empty hp]

/-- One-site marginals are preserved with the partition forgotten. -/
theorem recomb_site (hw : Prob w) (hp : Prob p) (i : V) (y : ∀ i, Y i) :
    marg (recomb w p) {i} y = marg p {i} y := by
  simp only [marg_mix,marg_site hp,← sum_mul,hw.sum,one_mul]

theorem prodLaw_split (hp : Prob p) (P : Partition V) : prodLaw (splitLaw P p) = prodLaw p :=
  funext fun y => prod_congr rfl fun i _ => marg_site hp P i y

theorem prodLaw_recomb (hw : Prob w) (hp : Prob p) : prodLaw (recomb w p) = prodLaw p :=
  funext fun y => prod_congr rfl fun i _ => recomb_site hw hp i y

/-- Total correlation as a difference of entropies. -/
theorem tc_entropy (hp : Prob p) : TC p = ∑ i, ent p {i} - ent p univ := by
  have e (y : ∀ i, Y i) : p y * log (p y / prodLaw p y) =
      ∑ i, p y * -log (marg p {i} y) - p y * -log (marg p univ y) := by
    by_cases z : p y = 0
    · simp [z]
    have pos : 0 < p y := lt_of_le_of_ne (hp.nn y) (Ne.symm z)
    have a (i : V) : marg p {i} y ≠ 0 := (pos.trans_le (marg_ge hp _ y)).ne'
    rw [prodLaw,log_div z (prod_ne_zero_iff.mpr fun i _ => a i),Real.log_prod fun i _ => a i,
      marg_univ,← mul_sum,sum_neg_distrib]
    ring
  unfold TC KL ent
  simp only [e,sum_sub_distrib]
  rw [sum_comm]

theorem tc_total (hp : Prob p) : TC p = total (ent p) := tc_entropy hp

theorem ent_sub (hp : Prob p) : Submod (ent p) := by
  rw [ent_law hp]
  exact Law.shannon _ _

theorem ent_mono (hp : Prob p) : Monotone (ent p) := by
  rw [ent_law hp]
  exact Law.increase _ _

/-- Entropy adds over the blocks. -/
theorem ent_split (hp : Prob p) (P : Partition V) :
    ent (splitLaw P p) univ = ∑ B ∈ P.parts, ent p B := by
  have h := clone_entropy (lawOn p hp) (letters p) (rep P)
  rw [← array_ent,array_clone,array_letters hp,block_tag hp,entropy_tag] at h
  rw [h]
  simp only [← ent_law hp]
  have g := prod_rep (M := Multiplicative ℝ) P fun B => Multiplicative.ofAdd (ent p B)
  have g' : ∑ j ∈ univ.image (rep P), ent p (part (rep P) j) = ∑ B ∈ P.parts, ent p B := g
  rw [← g']
  symm
  refine sum_subset (subset_univ _) fun j _ hj => ?_
  have e : part (rep P) j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => hj ?_
    exact mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩
  rw [e,(ent_sub hp).empty]

/-- Entropy lost to the partition, the quantity `L_P`. -/
def blockLoss (P : Partition V) (h : Finset V → ℝ) : ℝ := ∑ B ∈ P.parts, h B - h univ

/-- The marginal law of one letter. -/
def site (p : (∀ i, Y i) → ℝ) (i : V) (a : Y i) : ℝ := by
  classical exact ∑ x : ∀ i, Y i, if x i = a then p x else 0

theorem marg_single (p : (∀ i, Y i) → ℝ) (i : V) (y : ∀ i, Y i) :
    marg p {i} y = site p i (y i) := by
  classical
  unfold marg site
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x i = y i
  · rw [if_pos h,if_pos fun j hj => by rw [mem_singleton.mp hj]; exact h.symm]
  · rw [if_neg h,if_neg fun g => h (g i (mem_singleton_self i)).symm]

/-- The entropy of one letter. -/
theorem ent_single (p : (∀ i, Y i) → ℝ) (i : V) :
    ent p {i} = ∑ a : Y i, negMulLog (site p i a) := by
  classical
  unfold ent
  simp only [marg_single,negMulLog,neg_mul,mul_neg,sum_neg_distrib]
  congr 1
  have e (a : Y i) : site p i a * log (site p i a) =
      ∑ x : ∀ i, Y i, if x i = a then p x * log (site p i a) else 0 := by
    conv_lhs => rw [site,sum_mul]
    exact sum_congr rfl fun x _ => ite_zero_mul _ _ _
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq univ (x i),if_pos (mem_univ _)]

theorem site_congr {q : (∀ i, Y i) → ℝ} (h : ∀ i y, marg q {i} y = marg p {i} y) (i : V)
    (a : Y i) : site q i a = site p i a := by
  classical
  by_cases some : ∃ y : ∀ i, Y i, y i = a
  · obtain ⟨y,rfl⟩ := some
    rw [← marg_single,← marg_single,h]
  · push Not at some
    simp [site,some]

theorem ent_site {q : (∀ i, Y i) → ℝ} (h : ∀ i y, marg q {i} y = marg p {i} y) (i : V) :
    ent q {i} = ent p {i} := by
  simp only [ent_single,site_congr h]

theorem tc_split (hp : Prob p) (P : Partition V) :
    TC (splitLaw P p) = TC p - blockLoss P (ent p) := by
  rw [tc_entropy (prob_split hp P),tc_entropy hp,ent_split hp,blockLoss]
  simp only [ent_site (marg_site hp P)]
  ring

/-- The first equality in (3). -/
theorem balance (hw : Prob w) (hp : Prob p) :
    TC (recomb w p) + hiddenCost w p = ∑ P, w P * TC (splitLaw P p) := by
  have h := selector_identity (lawOn w hw) (fun P => rep P.1) (prob_tag hp)
  rw [cost_tag hw hp,averaged_tag hw hp,entropy_tag] at h
  simp only [block_tag hp,entropy_tag] at h
  have g := sum_pos_part hw.nn fun P => ent (splitLaw P p) univ
  change hiddenCost w p = ent (recomb w p) univ -
    ∑ r : {P // 0 < w P}, w r * ent (splitLaw r.1 p) univ at h
  rw [g] at h
  rw [h,tc_entropy (prob_recomb hw hp)]
  simp only [tc_entropy (prob_split hp _),ent_site (marg_site hp _),
    ent_site (recomb_site hw hp),mul_sub,sum_sub_distrib,← sum_mul,hw.sum]
  ring

/-- The second equality in (3). -/
theorem balance_loss (hw : Prob w) (hp : Prob p) :
    TC (recomb w p) + hiddenCost w p = TC p - ∑ P, w P * blockLoss P (ent p) := by
  rw [balance hw hp]
  simp only [tc_split hp,mul_sub,sum_sub_distrib,← sum_mul,hw.sum,one_mul]

/-- The inequality in (3). -/
theorem balance_le (hw : Prob w) (hp : Prob p) :
    TC (recomb w p) + hiddenCost w p ≤ coef w univ * TC p := by
  have h := charge (lawOn w hw) (fun P => rep P.1) (lawOn p hp) (letters p) (controls_coef hw)
  rwa [out_law hw hp,array_letters hp,cost_tag hw hp,← ent_law hp,← tc_total hp,
    ← tc_total (prob_recomb hw hp)] at h

theorem hidden_nonneg (hw : Prob w) (hp : Prob p) : 0 ≤ hiddenCost w p := by
  rw [← cost_tag hw hp]
  exact cost_nonneg _ _ (prob_tag hp)

theorem tc_nonneg (hp : Prob p) : 0 ≤ TC p := by
  rw [tc_total hp,ent_law hp]
  have h := subset_total ∅ (lawOn p hp) (letters p)
  have z : onSet ∅ ((lawOn p hp).H (letters p)) = 0 := by
    rw [onSet,sum_empty,(Law.shannon _ _).empty,sub_zero]
  rwa [z] at h

theorem contract (hw : Prob w) (hp : Prob p) : TC (recomb w p) ≤ coef w univ * TC p := by
  linarith [balance_le hw hp,hidden_nonneg hw hp]

end Recomb
#print axioms Recomb.marg_split
#print axioms Recomb.tc_entropy
#print axioms Recomb.ent_split
#print axioms Recomb.balance
#print axioms Recomb.balance_loss
#print axioms Recomb.balance_le
#print axioms Recomb.contract
