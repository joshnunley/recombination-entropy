import Rates

/-! Large times. The profile decays with the rate of the pair that is hardest to
separate, up to half the number of sites. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {w : Partition V → ℝ}

/-- Repeated uses are at most the colliding pairs. -/
theorem uses_pairs (P : Partition V) (S : Finset V) :
    (S.card : ℝ) - meets P S ≤ (∑ x ∈ S.offDiag, inside P {x.1,x.2}) / 2 := by
  have l : (S.card : ℝ) - meets P S = ∑ B ∈ P.parts, (((S ∩ B).card : ℝ) - hit S B) := by
    rw [← inside_uses]
    unfold inside
    simp only [mul_sum]
    rw [sum_comm]
    simp only [block_alt]
  have r : ∑ x ∈ S.offDiag, inside P {x.1,x.2} =
      ∑ B ∈ P.parts, (((S ∩ B).card : ℝ) * (S ∩ B).card - (S ∩ B).card) := by
    unfold inside
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have e : S.offDiag.filter (fun x => {x.1,x.2} ⊆ B) = (S ∩ B).offDiag := by
      ext x
      simp only [mem_filter,mem_offDiag,insert_subset_iff,singleton_subset_iff,mem_inter]
      tauto
    rw [e,offDiag_card,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul]
  rw [l,r,sum_div]
  refine sum_le_sum fun B _ => ?_
  unfold hit
  split_ifs with h
  · have c : (1 : ℝ) ≤ (S ∩ B).card := by exact_mod_cast card_pos.mpr h
    by_cases two : (S ∩ B).card = 1
    · rw [two]
      norm_num
    · have : (2 : ℝ) ≤ (S ∩ B).card := by
        have := card_pos.mpr h
        exact_mod_cast (by omega : 2 ≤ (S ∩ B).card)
      nlinarith
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

theorem price_pairs (hw : Prob w) {S : Finset V} (hS : 2 ≤ S.card) {q : ℝ}
    (h : ∀ i j : V, i ≠ j → joined w {i,j} ≤ q) : price w S ≤ S.card / 2 * q := by
  have a : (S.card : ℝ) - meanMeets w S ≤ (∑ x ∈ S.offDiag, joined w {x.1,x.2}) / 2 := by
    have l : (S.card : ℝ) - meanMeets w S = ∑ P, w P * ((S.card : ℝ) - meets P S) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.sum,one_mul]
      rfl
    have r : ∑ x ∈ S.offDiag, joined w {x.1,x.2} =
        ∑ P, w P * ∑ x ∈ S.offDiag, inside P {x.1,x.2} := by
      unfold joined
      rw [sum_comm]
      simp only [mul_sum]
    rw [l,r,sum_div]
    refine sum_le_sum fun P _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (uses_pairs P S) (hw.nn P)
  have b : ∑ x ∈ S.offDiag, joined w {x.1,x.2} ≤ ((S.card : ℝ) * S.card - S.card) * q := by
    calc
      _ ≤ ∑ _x ∈ S.offDiag, q := sum_le_sum fun x hx => h x.1 x.2 (mem_offDiag.mp hx).2.2
      _ = _ := by rw [sum_const,nsmul_eq_mul,offDiag_card,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul]
  rw [price,div_le_iff₀ (card_gap hS)]
  linarith

theorem price_pair (hw : Prob w) {i j : V} (ij : i ≠ j) : price w {i,j} = joined w {i,j} := by
  have c : ({i,j} : Finset V).card = 2 := card_pair ij
  rw [price_joined hw,altPrice,c]
  rw [sum_eq_single_of_mem {i,j} (mem_powerset_self _)]
  · rw [sign,if_pos c.ge,c]
    norm_num
  · intro A hA ne
    have lt : A.card < 2 := by
      rw [← c]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hA,ne⟩)
    rw [sign,if_neg (by omega),zero_mul]

/-- The slowest rate at which a pair is separated. -/
def PairRate (w : Partition V → ℝ) (d : ℝ) : Prop :=
  IsLeast {r : ℝ | ∃ i j : V, i ≠ j ∧ 1 - joined w {i,j} = r} d

theorem pairRate_exists (hV : 2 ≤ Fintype.card V) (w : Partition V → ℝ) : ∃ d, PairRate w d := by
  have ne : ((univ : Finset V).offDiag).Nonempty := by
    obtain ⟨i,j,h⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    exact ⟨(i,j),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩⟩
  obtain ⟨x,hx,m⟩ := exists_min_image _ (fun x : V × V => 1 - joined w {x.1,x.2}) ne
  refine ⟨_,⟨x.1,x.2,(mem_offDiag.mp hx).2.2,rfl⟩,?_⟩
  rintro _ ⟨i,j,h,rfl⟩
  exact m (i,j) (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩)

/-- Two-sided exponential bounds with the pair rate. -/
theorem large_times [Nonempty V] (hw : Prob w) {d : ℝ} (hd : PairRate w d) {t : ℝ} (ht : 0 ≤ t) :
    exp (-(d * t)) ≤ flowProfile w t ∧
      flowProfile w t ≤ Fintype.card V / 2 * exp (-(d * t)) := by
  obtain ⟨⟨i,j,ij,e⟩,least⟩ := hd
  have hf := prob_flow hw ht
  have pair {i j : V} : ({i,j} : Finset V).Nonempty := ⟨i,mem_insert_self _ _⟩
  rw [← coef_flow hw ht]
  constructor
  · have p := price_le (w := flow w t) (subset_univ {i,j}) (card_pair ij).ge
    rw [price_pair hf ij,joined_flow hw t pair,e] at p
    rwa [mul_comm d]
  · refine coef_le (by positivity) fun S _ hS => ?_
    refine (price_pairs hf hS (q := exp (-(d * t))) fun i j ij => ?_).trans ?_
    · rw [joined_flow hw t pair]
      have := least ⟨i,j,ij,rfl⟩
      refine exp_le_exp.mpr ?_
      nlinarith
    · refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      have : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
      linarith

end Recomb
#print axioms Recomb.uses_pairs
#print axioms Recomb.price_pairs
#print axioms Recomb.large_times
