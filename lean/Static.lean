import Balance

/-! Lemma 2 for every normalized submodular function. Adding a modular function
makes it nondecreasing and changes neither side. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {w : Partition V → ℝ}

/-- Expected loss minus the fraction `1 - c` of the total. -/
def surplus (w : Partition V → ℝ) (h : Finset V → ℝ) : ℝ :=
  ∑ P, w P * blockLoss P h - (1 - coef w univ) * total h

theorem sum_hit (P : Partition V) (S : Finset V) : ∑ B ∈ P.parts, hit S B = meets P S := by
  unfold hit meets
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [inter_comm]

theorem loss_add (P : Partition V) (f g : Finset V → ℝ) :
    blockLoss P (fun S => f S + g S) = blockLoss P f + blockLoss P g := by
  unfold blockLoss
  rw [sum_add_distrib]
  ring

theorem total_add (f g : Finset V → ℝ) :
    total (fun S => f S + g S) = total f + total g := by
  unfold total singles
  rw [sum_add_distrib]
  ring

theorem surplus_test (hw : Prob w) : Test (surplus w) where
  add f g := by
    unfold surplus
    simp only [loss_add,total_add,mul_add,sum_add_distrib]
    ring
  scale a f := by
    have l (P : Partition V) : w P * blockLoss P (fun S => a * f S) = a * (w P * blockLoss P f) := by
      unfold blockLoss
      rw [← mul_sum]
      ring
    have t : total (fun S => a * f S) = a * total f := by
      unfold total singles
      rw [← mul_sum]
      ring
    unfold surplus
    simp only [l,t,← mul_sum]
    ring
  compare f g le full one := by
    have t : total f = total g := by
      unfold total singles
      simp only [one,full]
    unfold surplus
    rw [t]
    refine sub_le_sub_right (sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ (hw.nn P)) _
    unfold blockLoss
    rw [full]
    exact sub_le_sub_right (sum_le_sum fun B _ => le B) _
  bits S := by
    have s : total (hit S) = S.card - hit S univ := by rw [total,hit_sum]
    have m : ∑ P, w P * blockLoss P (hit S) = meanMeets w S - hit S univ := by
      unfold blockLoss
      simp only [sum_hit,mul_sub,sum_sub_distrib,← sum_mul,hw.sum,one_mul]
      rfl
    unfold surplus
    rw [s,m]
    by_cases ne : S.Nonempty
    · have one : hit S univ = 1 := by simp [hit,ne]
      rw [one]
      by_cases big : 2 ≤ S.card
      · have p := price_le (w := w) (subset_univ S) big
        rw [price,div_le_iff₀ (card_gap big)] at p
        linarith
      · have c : S.card = 1 := by
          have := card_pos.mpr ne
          omega
        have := mean_ge hw ne
        rw [c]
        simpa using this
    · have e := not_nonempty_iff_eq_empty.mp ne
      subst e
      simp [hit,meanMeets,meets]

/-- A multiple of the cardinality makes a submodular function nondecreasing. -/
theorem lift_mono (h : Finset V → ℝ) :
    ∃ M : ℝ, Monotone fun S : Finset V => h S + M * S.card := by
  refine ⟨2 * ∑ S, |h S|,fun S T sub => ?_⟩
  have b (S : Finset V) : |h S| ≤ ∑ S, |h S| :=
    single_le_sum (f := fun S => |h S|) (fun _ _ => abs_nonneg _) (mem_univ S)
  have pos : 0 ≤ ∑ S, |h S| := sum_nonneg fun _ _ => abs_nonneg _
  rcases eq_or_ne S T with rfl | ne
  · exact le_rfl
  have c : (S.card : ℝ) + 1 ≤ T.card := by
    exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
  have s := (le_abs_self (h S)).trans (b S)
  have t := (neg_le_abs (h T)).trans (b T)
  change h S + 2 * (∑ S, |h S|) * S.card ≤ h T + 2 * (∑ S, |h S|) * T.card
  nlinarith

/-- Lemma 2. -/
theorem static_comparison (hw : Prob w) {h : Finset V → ℝ} (sub : Submod h) :
    (1 - coef w univ) * total h ≤ ∑ P, w P * blockLoss P h := by
  have C := surplus_test hw
  obtain ⟨M,mono⟩ := lift_mono h
  have add : Submod fun S : Finset V => h S + M * S.card := by
    refine ⟨by simp [sub.empty],fun S T => ?_⟩
    have c : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + T.card := by
      exact_mod_cast card_union_add_card_inter S T
    have p := sub.pair S T
    change h (S ∪ T) + M * (S ∪ T).card + (h (S ∩ T) + M * (S ∩ T).card) ≤
      h S + M * S.card + (h T + M * T.card)
    have e : M * ((S ∪ T).card : ℝ) + M * (S ∩ T).card = M * S.card + M * T.card := by
      rw [← mul_add,c,mul_add]
    linarith
  have zero : surplus w (fun S : Finset V => M * (S.card : ℝ)) = 0 := by
    have l (P : Partition V) : blockLoss P (fun S : Finset V => (S.card : ℝ)) = 0 := by
      have : ∑ B ∈ P.parts, (B.card : ℝ) = (univ : Finset V).card := by
        exact_mod_cast P.sum_card_parts
      rw [blockLoss,this,sub_self]
    have t : total (fun S : Finset V => (S.card : ℝ)) = 0 := by simp [total,singles]
    rw [C.scale M fun S : Finset V => (S.card : ℝ)]
    simp [surplus,l,t]
  have key := C.polymatroid _ add mono
  rw [C.add h fun S : Finset V => M * (S.card : ℝ),zero,add_zero] at key
  exact sub_nonneg.mp key

end Recomb
#print axioms Recomb.surplus_test
#print axioms Recomb.static_comparison
