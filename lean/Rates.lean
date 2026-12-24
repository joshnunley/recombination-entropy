import Evolution

/-! Theorem 5, the exact exponential rates. In discrete time the smallest base
is the coefficient. In continuous time the largest rate is one minus the
coefficient, although large times can decay faster. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {w : Partition V → ℝ}

section maximum
variable {z z' : Finset V → ℝ}

theorem alt_le {S : Finset V} (hS : 2 ≤ S.card) : altPrice z S ≤ timeProfile z := by
  have m : S ∈ tests (univ : Finset V) := mem_tests.mpr ⟨subset_univ S,hS⟩
  rw [timeProfile,dif_pos ⟨S,m⟩]
  exact le_sup' (altPrice z) m

theorem profile_attained (hV : 2 ≤ Fintype.card V) (z : Finset V → ℝ) :
    ∃ S : Finset V, 2 ≤ S.card ∧ altPrice z S = timeProfile z := by
  have h : (tests (univ : Finset V)).Nonempty :=
    ⟨univ,mem_tests.mpr ⟨Subset.rfl,by rwa [card_univ]⟩⟩
  obtain ⟨S,hS,e⟩ := exists_mem_eq_sup' h (altPrice z)
  exact ⟨S,(mem_tests.mp hS).2,by rw [timeProfile,dif_pos h,e]⟩

theorem profile_le (hV : 2 ≤ Fintype.card V) {q : ℝ}
    (h : ∀ S : Finset V, 2 ≤ S.card → altPrice z S ≤ q) : timeProfile z ≤ q := by
  obtain ⟨S,hS,e⟩ := profile_attained hV z
  rw [← e]
  exact h S hS

theorem alt_close {S : Finset V} (hS : 2 ≤ S.card) {ε : ℝ}
    (h : ∀ A : Finset V, 2 ≤ A.card → |z A - z' A| ≤ ε) :
    |altPrice z S - altPrice z' S| ≤ 2 ^ Fintype.card V * ε := by
  have gap : 1 ≤ (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h S hS)
  have e : altPrice z S - altPrice z' S =
      (∑ A ∈ S.powerset, sign A * (z A - z' A)) / (S.card - 1) := by
    unfold altPrice
    rw [← sub_div,← sum_sub_distrib]
    simp only [mul_sub]
  have b : |∑ A ∈ S.powerset, sign A * (z A - z' A)| ≤ 2 ^ Fintype.card V * ε := by
    calc
      _ ≤ ∑ A ∈ S.powerset, |sign A * (z A - z' A)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ S.powerset, ε := by
        refine sum_le_sum fun A _ => ?_
        by_cases c : 2 ≤ A.card
        · rw [abs_mul,sign,if_pos c,abs_pow,abs_neg,abs_one,one_pow,one_mul]
          exact h A c
        · rw [sign,if_neg c,zero_mul,abs_zero]
          exact hε
      _ = 2 ^ S.card * ε := by
        rw [sum_const,card_powerset,nsmul_eq_mul]
        push_cast
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (card_le_univ S)) hε
  rw [e,abs_div,abs_of_pos (by linarith : 0 < (S.card : ℝ) - 1)]
  exact (div_le_self (abs_nonneg _) gap).trans b

theorem profile_close (hV : 2 ≤ Fintype.card V) {ε : ℝ}
    (h : ∀ A : Finset V, 2 ≤ A.card → |z A - z' A| ≤ ε) :
    |timeProfile z - timeProfile z'| ≤ 2 ^ Fintype.card V * ε := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨S,hS,e⟩ := profile_attained hV z
    have a := (abs_le.mp (alt_close hS h)).2
    have b := alt_le (z := z') hS
    linarith
  · obtain ⟨S,hS,e⟩ := profile_attained hV z'
    have a := (abs_le.mp (alt_close hS h)).1
    have b := alt_le (z := z) hS
    linarith

end maximum

section discrete
variable [Nonempty V]

theorem discrete_one (hw : Prob w) : discreteProfile w 1 = coef w univ := by
  rw [coef_profile hw,discreteProfile]
  simp only [pow_one]

theorem iterate_prob {Y : V → Type} [∀ i, Fintype (Y i)] {p : (∀ i, Y i) → ℝ} (hw : Prob w)
    (hp : Prob p) (m : ℕ) : Prob ((recomb w)^[m] p) := by
  rw [generation_rep hw hp]
  exact prob_recomb (prob_generation hw m) hp

theorem iterate_contract {Y : V → Type} [∀ i, Fintype (Y i)] {p : (∀ i, Y i) → ℝ} (hw : Prob w)
    (hp : Prob p) (m : ℕ) : TC ((recomb w)^[m] p) ≤ coef w univ ^ m * TC p := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (contract hw (iterate_prob hw hp m)).trans
        (mul_le_mul_of_nonneg_left ih (coef_nonneg hw _))

theorem discrete_bound (hV : 2 ≤ Fintype.card V) (hw : Prob w) (m : ℕ) :
    discreteProfile w m ≤ coef w univ ^ m := by
  refine (discrete_supremum (Y := fun _ : V => Bool) hV hw m).2 ?_
  rintro _ ⟨p,hp,pos,rfl⟩
  exact (div_le_iff₀ pos).mpr (iterate_contract hw hp m)

/-- The smallest base in a discrete bound. -/
theorem least_base (hV : 2 ≤ Fintype.card V) (hw : Prob w) :
    IsLeast {b : ℝ | ∀ m : ℕ, discreteProfile w m ≤ b ^ m} (coef w univ) := by
  refine ⟨discrete_bound hV hw,fun b hb => ?_⟩
  have h := hb 1
  rwa [discrete_one hw,pow_one] at h

end discrete

theorem exp_second {x : ℝ} (hx : 0 ≤ x) : |exp (-x) - (1 - x)| ≤ x ^ 2 / 2 := by
  have lo := add_one_le_exp (-x)
  have up := quadratic_le_exp_of_nonneg hx
  rw [abs_of_nonneg (by linarith)]
  have pos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have inv : exp (-x) ≤ (1 + x + x ^ 2 / 2)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ pos up
  have b : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - x + x ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    nlinarith [sq_nonneg (x ^ 2)]
  linarith

/-- To first order in time each candidate is linear in the static price. -/
theorem alt_linear (hw : Prob w) {S : Finset V} (hS : 2 ≤ S.card) (h : ℝ) :
    altPrice (fun A => 1 - h * (1 - joined w A)) S = 1 - h * (1 - price w S) := by
  have gap := card_gap hS
  have ne : S.Nonempty := card_pos.mp (by omega)
  have a := alt S
  rw [if_pos ne] at a
  have e : ∑ A ∈ S.powerset, sign A * (1 - h * (1 - joined w A)) =
      (1 - h) * ((S.card : ℝ) - 1) + h * (S.card - meanMeets w S) := by
    rw [← a,← joined_uses hw S,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun A _ => by ring
  rw [altPrice,e,price]
  field_simp
  ring

/-- Expansion of the profile at time zero with an explicit error. -/
theorem flow_expansion (hV : 2 ≤ Fintype.card V) (hw : Prob w) {h : ℝ} (hh : 0 ≤ h) :
    |flowProfile w h - (1 - h * (1 - coef w univ))| ≤ 2 ^ Fintype.card V * (h ^ 2 / 2) := by
  have lin : timeProfile (fun A => 1 - h * (1 - joined w A)) = 1 - h * (1 - coef w univ) := by
    refine le_antisymm (profile_le hV fun S hS => ?_) ?_
    · rw [alt_linear hw hS]
      have := mul_le_mul_of_nonneg_left (price_le (w := w) (subset_univ S) hS) hh
      linarith
    · obtain ⟨S,_,hS,e⟩ := coef_attained (w := w) (D := univ) (by rwa [card_univ])
      rw [← e,← alt_linear hw hS]
      exact alt_le hS
  rw [← lin]
  refine profile_close hV fun A hA => ?_
  obtain ⟨lo,hi⟩ := joined_bounds hw (card_pos.mp (by omega : 0 < A.card))
  have x : 0 ≤ h * (1 - joined w A) := mul_nonneg hh (by linarith)
  refine (exp_second x).trans ?_
  have y : h * (1 - joined w A) ≤ h := mul_le_of_le_one_right hh (by linarith)
  have := pow_le_pow_left₀ x y 2
  linarith

variable [Nonempty V]

section solutions
variable {Y : V → Type} [∀ i, Fintype (Y i)] {p : ℝ → (∀ i, Y i) → ℝ}

theorem solution_shift (hw : Prob w) (hp : Solves w p) {s : ℝ} (hs : 0 ≤ s) :
    Solves w fun t => p (t + s) where
  start := by
    rw [zero_add]
    exact solution_prob hw hp hs
  equation t ht := by
    have h := hp.equation (t + s) (by linarith)
    have g : HasDerivWithinAt (fun t : ℝ => t + s) 1 (Set.Ici 0) t :=
      ((hasDerivAt_id t).add_const s).hasDerivWithinAt
    have r := HasDerivWithinAt.scomp t h g fun x hx => by
      have : (0 : ℝ) ≤ x := hx
      exact (by linarith : (0 : ℝ) ≤ x + s)
    rwa [one_smul] at r

theorem flow_contract (hw : Prob w) (hp : Solves w p) {t : ℝ} (ht : 0 ≤ t) :
    TC (p t) ≤ flowProfile w t * TC (p 0) := by
  rw [solution_rep hw hp ht,← coef_flow hw ht]
  exact contract (prob_flow hw ht) hp.start

end solutions

theorem flow_nonneg (hw : Prob w) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ flowProfile w t := by
  rw [← coef_flow hw ht]
  exact coef_nonneg (prob_flow hw ht) _

/-- Product laws are fixed, so the profile is submultiplicative. -/
theorem flow_submul (hV : 2 ≤ Fintype.card V) (hw : Prob w) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flowProfile w (s + t) ≤ flowProfile w s * flowProfile w t := by
  refine (continuous_supremum (Y := fun _ : V => Bool) hV hw (add_nonneg hs ht)).2 ?_
  rintro _ ⟨p,hp,pos,rfl⟩
  rw [div_le_iff₀ pos,mul_assoc]
  have a := flow_contract hw (solution_shift hw hp ht) hs
  simp only [zero_add] at a
  exact a.trans (mul_le_mul_of_nonneg_left (flow_contract hw hp ht) (flow_nonneg hw hs))

theorem flow_pow (hV : 2 ≤ Fintype.card V) (hw : Prob w) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    flowProfile w (n * t) ≤ flowProfile w t ^ n := by
  induction n with
  | zero =>
      have h := flow_expansion hV hw le_rfl
      simp only [zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
        mul_zero,abs_nonpos_iff] at h
      rw [Nat.cast_zero,zero_mul,pow_zero]
      linarith
  | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
      exact (flow_submul hV hw (by positivity) ht).trans
        (mul_le_mul_of_nonneg_right ih (flow_nonneg hw ht))

/-- The exponential bound, by subdividing time into equal pieces. -/
theorem flow_decay (hV : 2 ≤ Fintype.card V) (hw : Prob w) {t : ℝ} (ht : 0 ≤ t) :
    flowProfile w t ≤ exp (-((1 - coef w univ) * t)) := by
  let K : ℝ := 2 ^ Fintype.card V * (t ^ 2 / 2)
  have step (n : ℕ) (hn : 0 < n) :
      flowProfile w t ≤ exp (-((1 - coef w univ) * t) + K * (1 / n)) := by
    have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hh : 0 ≤ t / n := by positivity
    have e : (n : ℝ) * (t / n) = t := by field_simp
    have a := flow_pow hV hw hh n
    rw [e] at a
    refine a.trans ?_
    have b := (abs_le.mp (flow_expansion hV hw hh)).2
    have c := add_one_le_exp (-(t / n * (1 - coef w univ)) + 2 ^ Fintype.card V * ((t / n) ^ 2 / 2))
    have d : flowProfile w (t / n) ≤
        exp (-(t / n * (1 - coef w univ)) + 2 ^ Fintype.card V * ((t / n) ^ 2 / 2)) := by linarith
    refine (pow_le_pow_left₀ (flow_nonneg hw hh) d n).trans ?_
    rw [← exp_nat_mul]
    refine le_of_eq (congrArg exp ?_)
    simp only [K]
    field_simp
  have lim : Filter.Tendsto (fun n : ℕ => exp (-((1 - coef w univ) * t) + K * (1 / n)))
      Filter.atTop (nhds (exp (-((1 - coef w univ) * t)))) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
    rw [mul_zero] at h
    have g := h.const_add (-((1 - coef w univ) * t))
    rw [add_zero] at g
    exact (continuous_exp.tendsto _).comp g
  exact ge_of_tendsto lim ((Filter.eventually_gt_atTop 0).mono step)

/-- The largest rate with prefactor one. -/
theorem greatest_rate (hV : 2 ≤ Fintype.card V) (hw : Prob w) :
    IsGreatest {a : ℝ | ∀ t, 0 ≤ t → flowProfile w t ≤ exp (-(a * t))} (1 - coef w univ) := by
  refine ⟨fun t ht => flow_decay hV hw ht,fun a ha => ?_⟩
  by_contra no
  rw [not_le] at no
  have c1 := coef_le_one hw univ
  have a0 : 0 < a := by linarith
  let K : ℝ := 2 ^ Fintype.card V / 2 + a ^ 2 / 2
  have hK : 0 < K := by positivity
  let e := a - (1 - coef w univ)
  have he : 0 < e := by simp only [e]; linarith
  let h := e / (2 * K)
  have hh : 0 < h := by positivity
  have x := (abs_le.mp (flow_expansion hV hw hh.le)).1
  have y := (abs_le.mp (exp_second (mul_nonneg a0.le hh.le))).2
  have b := ha h hh.le
  have f : h * e ≤ K * h ^ 2 := by
    simp only [K,e]
    nlinarith
  have g : K * h ^ 2 = h * e / 2 := by
    simp only [h]
    field_simp
  nlinarith [mul_pos hh he]

/-- The rate as a minimum over sets. -/
theorem rate_minimum (hV : 2 ≤ Fintype.card V) (w : Partition V → ℝ) :
    IsLeast {r : ℝ | ∃ S : Finset V, 2 ≤ S.card ∧ (meanMeets w S - 1) / (S.card - 1) = r}
      (1 - coef w univ) := by
  have e {S : Finset V} (hS : 2 ≤ S.card) :
      (meanMeets w S - 1) / ((S.card : ℝ) - 1) = 1 - price w S := by
    have := card_gap hS
    rw [price]
    field_simp
    ring
  constructor
  · obtain ⟨S,_,hS,h⟩ := coef_attained (w := w) (D := univ) (by rwa [card_univ])
    exact ⟨S,hS,by rw [e hS,h]⟩
  · rintro _ ⟨S,hS,rfl⟩
    rw [e hS]
    linarith [price_le (w := w) (subset_univ S) hS]

end Recomb
#print axioms Recomb.profile_close
#print axioms Recomb.least_base
#print axioms Recomb.flow_expansion
#print axioms Recomb.flow_submul
#print axioms Recomb.flow_decay
#print axioms Recomb.greatest_rate
#print axioms Recomb.rate_minimum
