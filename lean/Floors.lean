import Limits

/-! Theorem 3, second part. With every letter of mass at least `ε` the loss in
the supremum is of the order of the inverse logarithm of `1 / ε`. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real Filter Topology
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  {w : Partition V → ℝ}

/-- Ratios of inputs whose letters all have mass at least `ε`. -/
def floorRatios (Y : V → Type) [∀ i, Fintype (Y i)] (w : Partition V → ℝ) (ε : ℝ) : Set ℝ :=
  {r | ∃ p : (∀ i, Y i) → ℝ, Prob p ∧ (∀ i a, ε ≤ site p i a) ∧ 0 < TC p ∧
    TC (recomb w p) / TC p = r}

/-- The supremum `c_ε`. -/
def floorCoef (Y : V → Type) [∀ i, Fintype (Y i)] (w : Partition V → ℝ) (ε : ℝ) : ℝ :=
  sSup (floorRatios Y w ε)

theorem coef_empty (w : Partition V → ℝ) : coef w ∅ = 0 := by
  have none : ¬ (tests (∅ : Finset V)).Nonempty := by
    rintro ⟨S,hS⟩
    have s := mem_tests.mp hS
    have := s.2.trans (card_le_card s.1)
    simp at this
  rw [coef,dif_neg none]

theorem floor_gap (hw : Prob w) (c1 : coef w univ < 1) {ε : ℝ} (lo : 0 < ε) (hi : ε ≤ 1) {r : ℝ}
    (hr : r ∈ floorRatios Y w ε) :
    coef w univ / (1 + coefficient (lawOn w hw) V ε) ≤ coef w univ - r := by
  obtain ⟨p,hp,floor,pos,rfl⟩ := hr
  have K := coefficient_nonneg hw lo hi
  have q := site_quantitative hw c1 hp ∅ lo hi fun i _ a => floor i a
  rw [coef_empty,zero_mul,zero_add] at q
  have j := mul_le_mul_of_nonneg_left (balance_le hw hp) K
  have e : coef w univ - TC (recomb w p) / TC p =
      (coef w univ * TC p - TC (recomb w p)) / TC p := by
    rw [sub_div,mul_div_cancel_right₀ _ pos.ne']
  rw [e,div_le_div_iff₀ (by positivity) pos]
  linarith

section letters
variable {X : Type} [Fintype X]

/-- Uniform law on one alphabet. -/
def even (X : Type) [Fintype X] (_ : X) : ℝ := (Fintype.card X : ℝ)⁻¹

/-- Uniform law on the letters other than `a`. -/
def others (a : X) (x : X) : ℝ := by
  classical exact if x = a then 0 else ((Fintype.card X : ℝ) - 1)⁻¹

theorem card_large [Nontrivial X] : 1 < (Fintype.card X : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

theorem prob_even [Nontrivial X] : Prob (even X) := by
  have := card_large (X := X)
  refine ⟨fun _ => inv_nonneg.mpr (by linarith),?_⟩
  unfold even
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by linarith)]

theorem prob_others [Nontrivial X] (a : X) : Prob (others a) := by
  classical
  have c := card_large (X := X)
  constructor
  · intro x
    unfold others
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (by linarith)
  · have e (x : X) : others a x = ((Fintype.card X : ℝ) - 1)⁻¹ -
        if x = a then ((Fintype.card X : ℝ) - 1)⁻¹ else 0 := by
      unfold others
      split_ifs <;> simp
    simp only [e]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq' univ a,if_pos (mem_univ a)]
    have : (Fintype.card X : ℝ) - 1 ≠ 0 := by linarith
    field_simp

end letters

theorem site_mix (A B : (∀ i, Y i) → ℝ) (u v : ℝ) (i : V) (x : Y i) :
    site (fun y => u * A y + v * B y) i x = u * site A i x + v * site B i x := by
  classical
  unfold site
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem bitWords_site (S : Finset V) {u : ℝ} (lo : 0 < u) (hi : u < 1) {a b : ∀ i, Y i → ℝ}
    (ha : ∀ i, Prob (a i)) (hb : ∀ i, Prob (b i)) (i : V) (x : Y i) :
    site (bitWords S u lo hi a b) i x =
      u * (if i ∈ S then b i x else a i x) + (1 - u) * a i x := by
  let c (i : V) (x : Y i) : ℝ := if i ∈ S then b i x else a i x
  have hc (i : V) : Prob (c i) := by
    by_cases h : i ∈ S
    · have : c i = b i := funext fun x => if_pos h
      rw [this]
      exact hb i
    · have : c i = a i := funext fun x => if_neg h
      rw [this]
      exact ha i
  have e : bitWords S u lo hi a b = fun y => u * product c y + (1 - u) * product a y :=
    funext fun y => bitWords_value S lo hi y
  rw [e,site_mix,site_product hc,site_product ha]

/-- Inputs meeting the floor lose at most the inverse logarithm. -/
theorem floor_input [∀ i, Nontrivial (Y i)] (hw : Prob w) {S : Finset V} (hS : 2 ≤ S.card)
    {ε : ℝ} (lo : 0 < ε) (hi : ε < 1) (room : ∀ i, ε * Fintype.card (Y i) ≤ 1) :
    ∃ r ∈ floorRatios Y w ε,
      price w S - Fintype.card V * HE w / ((S.card - 1) * log ε⁻¹) ≤ r := by
  classical
  choose α _ _ using fun i => exists_pair_ne (Y i)
  let a (i : V) : Y i → ℝ := if i ∈ S then others (α i) else even (Y i)
  have ha (i : V) : Prob (a i) := by
    change Prob (if i ∈ S then others (α i) else even (Y i))
    split_ifs
    · exact prob_others _
    · exact prob_even
  have hb (i : V) := prob_atom (α i)
  have apart : ∀ i ∈ S, ∀ x, a i x = 0 ∨ atom (α i) x = 0 := by
    intro i h x
    by_cases e : x = α i
    · left
      change (if i ∈ S then others (α i) else even (Y i)) x = 0
      rw [if_pos h]
      exact if_pos e
    · exact .inr (atom_off e)
  refine ⟨_,⟨bitWords S ε lo hi a fun i => atom (α i),bitWords_prob S lo hi ha hb,?_,
    bitWords_pos hS ha hb apart lo hi,rfl⟩,bitWords_ratio hw hS ha hb apart lo hi⟩
  intro i x
  have c := card_large (X := Y i)
  have large : ε ≤ (Fintype.card (Y i) : ℝ)⁻¹ := by
    rw [le_inv_comm₀ lo (by linarith),← one_div,le_div_iff₀ lo,mul_comm]
    exact room i
  rw [bitWords_site S lo hi ha hb]
  by_cases h : i ∈ S
  · have av : a i x = others (α i) x := by
      change (if i ∈ S then others (α i) else even (Y i)) x = _
      rw [if_pos h]
    rw [if_pos h,av]
    by_cases e : x = α i
    · have o : others (α i) x = 0 := if_pos e
      rw [o,e,atom_self]
      linarith
    · have o : others (α i) x = ((Fintype.card (Y i) : ℝ) - 1)⁻¹ := if_neg e
      rw [o,atom_off e,mul_zero,zero_add,← div_eq_mul_inv,le_div_iff₀ (by linarith)]
      linarith [room i]
  · have av : a i x = even (Y i) x := by
      change (if i ∈ S then others (α i) else even (Y i)) x = _
      rw [if_neg h]
    rw [if_neg h,av]
    unfold even
    linarith

/-- Theorem 3, second part. -/
theorem floor_rate [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w)
    (c0 : 0 < coef w univ) (c1 : coef w univ < 1) :
    ∃ C₁ C₂ ε₀ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      IsLUB (floorRatios Y w ε) (floorCoef Y w ε) ∧
      C₁ / log ε⁻¹ ≤ coef w univ - floorCoef Y w ε ∧
      coef w univ - floorCoef Y w ε ≤ C₂ / log ε⁻¹ := by
  obtain ⟨S,_,hS,top⟩ := coef_attained (w := w) (D := univ) (by rwa [card_univ])
  have gap := card_gap hS
  let A := 4 * (factor (lawOn w hw) V) ^ 2
  let n : ℝ := Fintype.card V
  have hA : 0 ≤ A := by positivity
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let C := coef w univ / (1 + A * (2 + n))
  let B := n * HE w / (S.card - 1)
  let total := ∑ i, (Fintype.card (Y i) : ℝ)
  have ht : 0 ≤ total := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hC : 0 < C := by positivity
  refine ⟨C,max C B,min (exp (-1)) (1 + total)⁻¹,hC,le_max_left _ _,
    lt_min (exp_pos _) (by positivity),fun ε lo small => ?_⟩
  have s1 := small.trans_le (min_le_left _ _)
  have s2 := small.trans_le (min_le_right _ _)
  have hi : ε < 1 := s1.trans (exp_lt_one_iff.mpr (by norm_num))
  have l : 1 < log ε⁻¹ := by
    rw [log_inv,lt_neg]
    exact (log_lt_iff_lt_exp lo).mpr s1
  have room (i : V) : ε * Fintype.card (Y i) ≤ 1 := by
    have m : (Fintype.card (Y i) : ℝ) ≤ total :=
      single_le_sum (f := fun i => (Fintype.card (Y i) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_univ i)
    have k : ε * (1 + total) < 1 := by rwa [← lt_div_iff₀ (by positivity),one_div]
    nlinarith
  obtain ⟨r,hr,near⟩ := floor_input (Y := Y) hw hS lo hi room
  have bdd : BddAbove (floorRatios Y w ε) := by
    refine ⟨coef w univ,?_⟩
    rintro _ ⟨p,hp,_,pos,rfl⟩
    exact ratio_le hw hp pos
  have lub : IsLUB (floorRatios Y w ε) (floorCoef Y w ε) := isLUB_csSup ⟨r,hr⟩ bdd
  refine ⟨lub,?_,?_⟩
  · have K := coefficient_nonneg hw lo hi.le
    have up : floorCoef Y w ε ≤ coef w univ -
        coef w univ / (1 + coefficient (lawOn w hw) V ε) := lub.2 fun s hs => by
      linarith [floor_gap hw c1 lo hi.le hs]
    have e : C / log ε⁻¹ ≤ coef w univ / (1 + coefficient (lawOn w hw) V ε) := by
      rw [div_div]
      refine div_le_div_of_nonneg_left c0.le (by positivity) ?_
      change 1 + A * (2 + n * log ε⁻¹) ≤ (1 + A * (2 + n)) * log ε⁻¹
      nlinarith [mul_nonneg hA (by linarith : (0:ℝ) ≤ log ε⁻¹ - 1)]
    linarith
  · have a := lub.1 hr
    have e : Fintype.card V * HE w / (((S.card : ℝ) - 1) * log ε⁻¹) = B / log ε⁻¹ := by
      rw [div_mul_eq_div_div]
    rw [e,top] at near
    have m : B / log ε⁻¹ ≤ max C B / log ε⁻¹ :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)
    linarith

end Recomb
#print axioms Recomb.floor_gap
#print axioms Recomb.bitWords_site
#print axioms Recomb.floor_input
#print axioms Recomb.floor_rate
