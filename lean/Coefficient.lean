import Blocks

/-! The coefficient of a partition law, a maximum over the subsets of a given
set of sites, and its value one. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {w : Partition V → ℝ}

def tests (D : Finset V) : Finset (Finset V) := D.powerset.filter fun S => 2 ≤ S.card

theorem mem_tests {D S : Finset V} : S ∈ tests D ↔ S ⊆ D ∧ 2 ≤ S.card := by simp [tests]

/-- Expected number of repeated uses divided by the size minus one. -/
def price (w : Partition V → ℝ) (S : Finset V) : ℝ :=
  ((S.card : ℝ) - meanMeets w S) / (S.card - 1)

/-- The largest price inside `D`, and zero when `D` has fewer than two sites. -/
def coef (w : Partition V → ℝ) (D : Finset V) : ℝ :=
  if h : (tests D).Nonempty then (tests D).sup' h (price w) else 0

theorem card_gap {S : Finset V} (hS : 2 ≤ S.card) : 0 < (S.card : ℝ) - 1 := by
  have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
  linarith

theorem mean_le (hw : Prob w) (S : Finset V) : meanMeets w S ≤ S.card := by
  calc
    _ ≤ ∑ P, w P * (S.card : ℝ) := sum_le_sum fun P _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast meets_le P S) (hw.nn P)
    _ = _ := by rw [← sum_mul,hw.sum,one_mul]

theorem price_nonneg (hw : Prob w) {S : Finset V} (hS : 2 ≤ S.card) : 0 ≤ price w S :=
  div_nonneg (sub_nonneg.mpr (mean_le hw S)) (card_gap hS).le

theorem price_le {D S : Finset V} (sub : S ⊆ D) (hS : 2 ≤ S.card) : price w S ≤ coef w D := by
  have m : S ∈ tests D := mem_tests.mpr ⟨sub,hS⟩
  rw [coef,dif_pos ⟨S,m⟩]
  exact le_sup' (price w) m

theorem coef_nonneg (hw : Prob w) (D : Finset V) : 0 ≤ coef w D := by
  by_cases h : (tests D).Nonempty
  · obtain ⟨S,hS⟩ := h
    have s := mem_tests.mp hS
    exact (price_nonneg hw s.2).trans (price_le s.1 s.2)
  · rw [coef,dif_neg h]

/-- Some set attains the maximum. -/
theorem coef_attained {D : Finset V} (hD : 2 ≤ D.card) :
    ∃ S, S ⊆ D ∧ 2 ≤ S.card ∧ price w S = coef w D := by
  have h : (tests D).Nonempty := ⟨D,mem_tests.mpr ⟨Subset.rfl,hD⟩⟩
  obtain ⟨S,hS,e⟩ := exists_mem_eq_sup' h (price w)
  exact ⟨S,(mem_tests.mp hS).1,(mem_tests.mp hS).2,by rw [coef,dif_pos h,e]⟩

theorem coef_le {D : Finset V} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ S, S ⊆ D → 2 ≤ S.card → price w S ≤ q) : coef w D ≤ q := by
  unfold coef
  split
  · exact sup'_le _ _ fun S hS => h S (mem_tests.mp hS).1 (mem_tests.mp hS).2
  · exact hq

theorem coef_mono (hw : Prob w) {D E : Finset V} (h : D ⊆ E) : coef w D ≤ coef w E :=
  coef_le (coef_nonneg hw E) fun _ sub hS => price_le (sub.trans h) hS

/-- Agreement with the tests of the label model. -/
theorem controls_iff (hw : Prob w) {q : ℝ} :
    Controls (lawOn w hw) (fun P => rep P.1) q ↔ ∀ S : Finset V, 2 ≤ S.card → price w S ≤ q := by
  refine forall_congr' fun S => forall_congr' fun hS => ?_
  rw [expect_rep,price,div_le_iff₀ (card_gap hS)]

theorem controls_coef (hw : Prob w) :
    Controls (lawOn w hw) (fun P => rep P.1) (coef w univ) :=
  (controls_iff hw).mpr fun S hS => price_le (subset_univ S) hS

theorem local_coef (hw : Prob w) (D : Finset V) :
    Local D (lawOn w hw) (fun P => rep P.1) (coef w D) := by
  refine ⟨coef_nonneg hw D,fun S sub hS => ?_⟩
  rw [expect_rep,← div_le_iff₀ (card_gap hS)]
  exact price_le sub hS

theorem meets_pos (P : Partition V) {S : Finset V} (hS : S.Nonempty) : 1 ≤ meets P S := by
  rw [← occupied_rep]
  exact card_pos.mpr (hS.image _)

theorem mean_ge (hw : Prob w) {S : Finset V} (hS : S.Nonempty) : 1 ≤ meanMeets w S := by
  calc
    _ = ∑ P, w P * (1 : ℝ) := by rw [← sum_mul,hw.sum,one_mul]
    _ ≤ _ := sum_le_sum fun P _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast meets_pos P hS) (hw.nn P)

theorem price_le_one (hw : Prob w) {S : Finset V} (hS : 2 ≤ S.card) : price w S ≤ 1 := by
  rw [price,div_le_one (card_gap hS)]
  linarith [mean_ge hw (card_pos.mp (by omega : 0 < S.card))]

theorem coef_le_one (hw : Prob w) (D : Finset V) : coef w D ≤ 1 :=
  coef_le zero_le_one fun _ _ hS => price_le_one hw hS

/-- A set of price one stays in a single block almost surely. -/
theorem price_one (hw : Prob w) {S : Finset V} (hS : 2 ≤ S.card) :
    price w S = 1 ↔ ∀ P, 0 < w P → ∀ i ∈ S, ∀ j ∈ S, P.part i = P.part j := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  have a : price w S = 1 ↔ ∑ P, w P * ((meets P S : ℝ) - 1) = 0 := by
    rw [price,div_eq_one_iff_eq (card_gap hS).ne']
    simp only [mul_sub,mul_one,sum_sub_distrib,hw.sum]
    unfold meanMeets
    constructor <;> intro h <;> linarith
  rw [a,sum_eq_zero_iff_of_nonneg fun P _ => mul_nonneg (hw.nn P)
    (sub_nonneg.mpr (by exact_mod_cast meets_pos P ne))]
  refine forall_congr' fun P => ?_
  simp only [mem_univ,true_imp_iff,mul_eq_zero]
  have one : (meets P S : ℝ) - 1 = 0 ↔ ∀ i ∈ S, ∀ j ∈ S, P.part i = P.part j := by
    rw [sub_eq_zero,Nat.cast_eq_one,← occupied_rep]
    constructor
    · intro h i hi j hj
      obtain ⟨a,ha⟩ := card_eq_one.mp h
      have e (k : V) (hk : k ∈ S) : rep P k = a := by
        have := mem_image_of_mem (rep P) hk
        rwa [ha,mem_singleton] at this
      exact (rep_eq P i j).mp ((e i hi).trans (e j hj).symm)
    · intro h
      obtain ⟨i,hi⟩ := ne
      refine card_eq_one.mpr ⟨rep P i,eq_singleton_iff_unique_mem.mpr
        ⟨mem_image_of_mem _ hi,fun x hx => ?_⟩⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (rep_eq P j i).mpr (h j hj i hi)
  rw [one]
  constructor
  · intro h pos
    exact h.resolve_left pos.ne'
  · intro h
    by_cases z : w P = 0
    · exact .inl z
    · exact .inr (h (lt_of_le_of_ne (hw.nn P) (Ne.symm z)))

/-- The coefficient is less than one exactly when every pair is separated with
positive probability. -/
theorem coef_lt_one (hw : Prob w) :
    coef w univ < 1 ↔ ∀ i j : V, i ≠ j → ∃ P, 0 < w P ∧ P.part i ≠ P.part j := by
  constructor
  · intro h i j ij
    by_contra no
    push Not at no
    have c : ({i,j} : Finset V).card = 2 := card_pair ij
    have one : price w {i,j} = 1 := (price_one hw c.ge).mpr fun P pos a ha b hb => by
      have e := no P pos
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [e]
    exact absurd (price_le (subset_univ _) c.ge) (by rw [one]; exact not_le.mpr h)
  · intro h
    by_cases big : 2 ≤ (univ : Finset V).card
    · obtain ⟨S,_,hS,e⟩ := coef_attained (w := w) big
      refine lt_of_le_of_ne (coef_le_one hw _) fun one => ?_
      obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨P,pos,sep⟩ := h i j ij
      exact sep ((price_one hw hS).mp (e.trans one) P pos i hi j hj)
    · have none : ¬ (tests (univ : Finset V)).Nonempty := by
        rintro ⟨S,hS⟩
        have s := mem_tests.mp hS
        exact big (s.2.trans (card_le_card s.1))
      rw [coef,dif_neg none]
      exact one_pos

end Recomb
#print axioms Recomb.coef_attained
#print axioms Recomb.controls_coef
#print axioms Recomb.local_coef
#print axioms Recomb.price_one
#print axioms Recomb.coef_lt_one
