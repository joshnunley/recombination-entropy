import Exact
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Field

/-! Two bits with both marginals fair. The largest remaining fraction is the
square of the probability that the bits are copied together. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real Filter Topology
namespace Recomb
section general
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  {w : Partition V → ℝ} {p : (∀ i, Y i) → ℝ}

/-- A single block copies the whole word. -/
theorem split_whole [Nonempty V] {P : Partition V} (h : ∀ i j, P.part i = P.part j) :
    splitLaw P p = p := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have u : P.part i = univ := eq_univ_of_forall fun j => by
    rw [h i j]
    exact P.mem_part (mem_univ j)
  have e : P.parts = {univ} := by
    ext B
    rw [mem_singleton]
    constructor
    · intro hB
      obtain ⟨j,hj⟩ := P.nonempty_of_mem_parts hB
      rw [← P.part_eq_of_mem hB hj,← h i j,u]
    · rintro rfl
      have m := P.part_mem.mpr (mem_univ i)
      rwa [u] at m
  funext y
  rw [splitLaw,e,prod_singleton,marg_univ]

/-- Separate blocks leave the product of the marginals. -/
theorem split_apart {P : Partition V} (h : ∀ i j, P.part i = P.part j → i = j) :
    splitLaw P p = prodLaw p := by
  have own (i : V) : P.part i = {i} := by
    ext j
    rw [mem_singleton]
    constructor
    · intro hj
      exact h j i (P.part_eq_of_mem (P.part_mem.mpr (mem_univ i)) hj)
    · rintro rfl
      exact P.mem_part (mem_univ j)
  funext y
  unfold splitLaw prodLaw
  symm
  refine prod_bij (fun i _ => {i}) (fun i _ => ?_) (fun i _ j _ e => singleton_injective e)
    (fun B hB => ?_) fun _ _ => rfl
  · rw [← own i]
    exact P.part_mem.mpr (mem_univ i)
  · obtain ⟨i,hi⟩ := P.nonempty_of_mem_parts hB
    exact ⟨i,mem_univ i,by rw [← own i,P.part_eq_of_mem hB hi]⟩

end general

/-- Total correlation of two fair bits with correlation `r`. -/
def fairValue (r : ℝ) : ℝ := ((1 + r) * log (1 + r) + (1 - r) * log (1 - r)) / 2

/-- The law of two fair bits with correlation `r`. -/
def fairLaw (r : ℝ) (y : Bool → Bool) : ℝ := (1 + if y false = y true then r else -r) / 4

/-- Probability that the two bits are copied together. -/
def both (w : Partition Bool → ℝ) : ℝ := by
  classical exact ∑ P : Partition Bool, if P.part false = P.part true then w P else 0

theorem sum_words (g : (Bool → Bool) → ℝ) : ∑ y, g y =
    g (fun _ => false) + g (fun i => i) + g (fun i => !i) + g (fun _ => true) := by
  have e : (univ : Finset (Bool → Bool)) =
      {fun _ => false,fun i => i,fun i => !i,fun _ => true} := by decide
  rw [e,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  ring

theorem fair_prob {r : ℝ} (h : |r| ≤ 1) : Prob (fairLaw r) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  refine ⟨fun y => ?_,?_⟩
  · unfold fairLaw
    split_ifs <;> linarith
  · rw [sum_words]
    simp [fairLaw]
    ring

theorem fair_marg (r : ℝ) (i : Bool) (y : Bool → Bool) : marg (fairLaw r) {i} y = 1 / 2 := by
  classical
  unfold marg
  rw [sum_words]
  cases i <;> rcases h1 : y false <;> rcases h2 : y true <;>
    simp [fairLaw,h1,h2] <;> ring

/-- Every law of two bits with fair marginals has this form. -/
theorem fair_form {p : (Bool → Bool) → ℝ} (hp : Prob p)
    (fair : ∀ i y, marg p {i} y = 1 / 2) : ∃ r, |r| ≤ 1 ∧ p = fairLaw r := by
  classical
  have a := fair false fun _ => false
  have b := fair true fun _ => false
  have s := hp.sum
  unfold marg at a b
  rw [sum_words] at a b s
  simp at a b
  have h1 := hp.nn fun _ => false
  have h2 := hp.nn fun i => i
  refine ⟨4 * p (fun _ => false) - 1,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · funext y
    have e : y ∈ (univ : Finset (Bool → Bool)) := mem_univ y
    have c : (univ : Finset (Bool → Bool)) =
      {fun _ => false,fun i => i,fun i => !i,fun _ => true} := by decide
    rw [c] at e
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl <;> simp [fairLaw] <;> linarith

theorem fair_recomb {w : Partition Bool → ℝ} (hw : Prob w) (r : ℝ) :
    recomb w (fairLaw r) = fairLaw (both w * r) := by
  classical
  have pr : prodLaw (fairLaw r) = fun _ => 1 / 4 := by
    funext y
    simp only [prodLaw,fair_marg,Fintype.prod_bool]
    norm_num
  have t (P : Partition Bool) (y : Bool → Bool) : w P * splitLaw P (fairLaw r) y =
      w P / 4 + (if P.part false = P.part true then w P else 0) *
        ((if y false = y true then r else -r) / 4) := by
    by_cases h : P.part false = P.part true
    · rw [split_whole (P := P) (by rintro (_|_) (_|_) <;> first | rfl | exact h | exact h.symm),if_pos h,fairLaw]
      ring
    · rw [split_apart (P := P) (by rintro (_|_) (_|_) e <;> simp_all [eq_comm]),pr,if_neg h]
      ring
  funext y
  unfold recomb
  simp only [t]
  rw [sum_add_distrib,← sum_mul,← sum_div,hw.sum]
  change 1 / 4 + both w * _ = _
  unfold fairLaw
  split_ifs <;> ring

theorem both_bounds {w : Partition Bool → ℝ} (hw : Prob w) : 0 ≤ both w ∧ both w ≤ 1 := by
  classical
  constructor
  · exact sum_nonneg fun P _ => ite_nonneg (hw.nn P) le_rfl
  · rw [← hw.sum]
    refine sum_le_sum fun P _ => ?_
    split_ifs
    · exact le_rfl
    · exact hw.nn P

theorem fair_tc (r : ℝ) : TC (fairLaw r) = fairValue r := by
  have pr : prodLaw (fairLaw r) = fun _ => 1 / 4 := by
    funext y
    simp only [prodLaw,fair_marg,Fintype.prod_bool]
    norm_num
  unfold TC KL
  rw [pr,sum_words]
  have a : (1 + r) / 4 / (1 / 4) = 1 + r := by ring
  have b : (1 + -r) / 4 / (1 / 4) = 1 - r := by ring
  simp [fairLaw,-one_div]
  rw [a,b]
  unfold fairValue
  ring

/-- Coefficients of the power series. -/
def fairCoef (l : ℕ) : ℝ := 1 / ((2 * l + 1) * (2 * l + 2))

theorem coef_pos (l : ℕ) : 0 < fairCoef l := by unfold fairCoef; positivity

theorem coef_bound (l : ℕ) : fairCoef l ≤ 1 / ((l + 1 : ℕ) : ℝ) ^ 2 := by
  unfold fairCoef
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)])

theorem coef_summable : Summable fairCoef := by
  refine Summable.of_nonneg_of_le (fun l => (coef_pos l).le) coef_bound ?_
  exact (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)

theorem series_inside {r : ℝ} (h : |r| < 1) :
    HasSum (fun l => fairCoef l * r ^ (2 * l + 2)) (fairValue r) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  have a := (hasSum_log_sub_log_of_abs_lt_one h).mul_left (r / 2)
  have sq : |r ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) h two_ne_zero
  have b := (hasSum_pow_div_log_of_abs_lt_one sq).mul_left (1 / 2)
  have c := a.sub b
  have e : r / 2 * (log (1 + r) - log (1 - r)) - 1 / 2 * -log (1 - r ^ 2) = fairValue r := by
    have f : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
    rw [f,log_mul (by linarith) (by linarith)]
    unfold fairValue
    ring
  rw [e] at c
  refine c.congr_fun ?_ |> fun x => x
  intro l
  unfold fairCoef
  have p : (r ^ 2) ^ (l + 1) = r ^ (2 * l + 2) := by rw [← pow_mul]; ring_nf
  have q : r * r ^ (2 * l + 1) = r ^ (2 * l + 2) := by ring
  rw [p,← q]
  field_simp
  ring

/-- The power series, extended to the end points by continuity. -/
theorem fair_series {r : ℝ} (h : |r| ≤ 1) :
    HasSum (fun l => fairCoef l * r ^ (2 * l + 2)) (fairValue r) := by
  have bound (l : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      ‖fairCoef l * x ^ (2 * l + 2)‖ ≤ fairCoef l := by
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (coef_pos l)]
    exact mul_le_of_le_one_right (coef_pos l).le (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))
  have c : ContinuousOn (fun x => ∑' l, fairCoef l * x ^ (2 * l + 2)) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun l => by fun_prop) coef_summable bound
  have v : Continuous fairValue := by
    have m : fairValue = fun r => ((1 + r) * log (1 + r) + (1 - r) * log (1 - r)) / 2 := rfl
    rw [m]
    exact ((continuous_mul_log.comp (continuous_const.add continuous_id)).add
      (continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2
  have inside : Set.EqOn (fun x => ∑' l, fairCoef l * x ^ (2 * l + 2)) fairValue
      (Set.Ioo (-1 : ℝ) 1) := fun x hx => (series_inside (abs_lt.mpr hx)).tsum_eq
  have cl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1) 1 := closure_Ioo (by norm_num)
  have all : Set.EqOn (fun x => ∑' l, fairCoef l * x ^ (2 * l + 2)) fairValue
      (Set.Icc (-1 : ℝ) 1) :=
    inside.of_subset_closure c v.continuousOn Set.Ioo_subset_Icc_self cl.ge
  have s : Summable fun l => fairCoef l * r ^ (2 * l + 2) :=
    Summable.of_norm_bounded coef_summable fun l => bound l r (abs_le.mp h)
  rw [← all (abs_le.mp h)]
  exact s.hasSum

theorem fair_scale {b r : ℝ} (lo : 0 ≤ b) (hi : b ≤ 1) (h : |r| ≤ 1) :
    fairValue (b * r) ≤ b ^ 2 * fairValue r := by
  have hb : |b * r| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg lo]
    exact mul_le_one₀ hi (abs_nonneg r) h
  refine hasSum_le (fun l => ?_) (fair_series hb) ((fair_series h).mul_left (b ^ 2))
  have e : (b * r) ^ (2 * l + 2) = b ^ (2 * l) * (b ^ 2 * r ^ (2 * l + 2)) := by ring
  have f : 0 ≤ b ^ 2 * r ^ (2 * l + 2) :=
    mul_nonneg (sq_nonneg b) (Even.pow_nonneg ⟨l + 1,by ring⟩ r)
  calc
    _ ≤ fairCoef l * (b ^ 2 * r ^ (2 * l + 2)) := by
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left f (pow_le_one₀ lo hi)) (coef_pos l).le
    _ = _ := by ring

theorem fair_lower {r : ℝ} (h : |r| ≤ 1) : r ^ 2 / 2 ≤ fairValue r := by
  have t := le_hasSum (fair_series h) 0 fun l _ =>
    mul_nonneg (coef_pos l).le (Even.pow_nonneg ⟨l + 1,by ring⟩ r)
  norm_num [fairCoef] at t
  linarith

theorem fair_upper {r : ℝ} (h : |r| ≤ 1) :
    fairValue r ≤ r ^ 2 / 2 + r ^ 4 * ∑' l, fairCoef l := by
  have s := (hasSum_nat_add_iff' 1).mpr (fair_series h)
  have c := (hasSum_nat_add_iff' 1).mpr coef_summable.hasSum
  simp only [sum_range_one] at s c
  have t := hasSum_le (fun l => ?_) s (c.mul_left (r ^ 4))
  · have z : 0 ≤ r ^ 4 := Even.pow_nonneg ⟨2,rfl⟩ r
    norm_num [fairCoef] at t
    norm_num [fairCoef]
    nlinarith
  · have e : r ^ (2 * (l + 1) + 2) = r ^ 4 * (r ^ 2) ^ l := by rw [← pow_mul]; ring
    have o : (r ^ 2) ^ l ≤ 1 := pow_le_one₀ (sq_nonneg r) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg r) h)
    rw [e]
    calc
      _ = fairCoef (l + 1) * r ^ 4 * (r ^ 2) ^ l := by ring
      _ ≤ fairCoef (l + 1) * r ^ 4 := mul_le_of_le_one_right
        (mul_nonneg (coef_pos _).le (Even.pow_nonneg ⟨2,rfl⟩ r)) o
      _ = _ := by ring

/-- With both marginals fair the sharp fraction is the square. -/
theorem fair_supremum {w : Partition Bool → ℝ} (hw : Prob w) :
    IsLUB {r | ∃ p : (Bool → Bool) → ℝ, Prob p ∧ (∀ i y, marg p {i} y = 1 / 2) ∧ 0 < TC p ∧
      TC (recomb w p) / TC p = r} (both w ^ 2) := by
  obtain ⟨lo,hi⟩ := both_bounds hw
  constructor
  · rintro _ ⟨p,hp,fair,pos,rfl⟩
    obtain ⟨r,hr,rfl⟩ := fair_form hp fair
    have hb : |both w * r| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg lo]
      exact mul_le_one₀ hi (abs_nonneg r) hr
    rw [fair_recomb hw,div_le_iff₀ pos,fair_tc r,fair_tc (both w * r)]
    exact fair_scale lo hi hr
  · intro s hs
    let K := ∑' l, fairCoef l
    have hK : 0 ≤ K := tsum_nonneg fun l => (coef_pos l).le
    have each (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : both w ^ 2 / (1 + 2 * r ^ 2 * K) ≤ s := by
      have hr : |r| ≤ 1 := by rwa [abs_of_pos h0]
      have hb : |both w * r| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg lo]
        exact mul_le_one₀ hi (abs_nonneg r) hr
      have low := fair_lower hr
      have pos : 0 < fairValue r := lt_of_lt_of_le (by positivity) low
      have m := hs ⟨fairLaw r,fair_prob hr,fair_marg r,by rwa [fair_tc r],rfl⟩
      rw [fair_recomb hw,fair_tc r,fair_tc (both w * r)] at m
      refine le_trans ?_ m
      rw [div_le_div_iff₀ (by positivity) pos]
      have up := fair_upper hr
      have l := fair_lower hb
      calc
        _ ≤ both w ^ 2 * (r ^ 2 / 2 + r ^ 4 * K) := mul_le_mul_of_nonneg_left up (sq_nonneg _)
        _ = (both w * r) ^ 2 / 2 * (1 + 2 * r ^ 2 * K) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)
    have t : Tendsto (fun r : ℝ => both w ^ 2 / (1 + 2 * r ^ 2 * K)) (𝓝[>] 0) (𝓝 (both w ^ 2)) := by
      have c : ContinuousAt (fun r : ℝ => both w ^ 2 / (1 + 2 * r ^ 2 * K)) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      have := c.tendsto
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,
        add_zero,div_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iic_mem_nhds one_pos)] with r h0 h1
    exact each r h0 h1

/-- The unrestricted coefficient on two sites is the probability itself. -/
theorem both_coef {w : Partition Bool → ℝ} (hw : Prob w) : coef w univ = both w := by
  classical
  have only (S : Finset Bool) (hS : 2 ≤ S.card) : S = univ :=
    eq_univ_of_card S (le_antisymm (card_le_univ S) (by simpa using hS))
  have m (P : Partition Bool) : w P * meets P univ =
      2 * w P - if P.part false = P.part true then w P else 0 := by
    have o : meets P univ = ((univ : Finset Bool).image (rep P)).card :=
      (occupied_rep P univ).symm
    rw [o]
    have e : (univ : Finset Bool).image (rep P) = {rep P true,rep P false} := by
      ext x; simp
    rw [e]
    by_cases h : P.part false = P.part true
    · have := (rep_eq P false true).mpr h
      rw [this,if_pos h]
      simp
      ring
    · have : rep P true ≠ rep P false := fun f => h ((rep_eq P true false).mp f).symm
      rw [card_pair this,if_neg h]
      push_cast
      ring
  have v : price w univ = both w := by
    unfold price meanMeets
    simp only [m,sum_sub_distrib,← mul_sum,hw.sum]
    simp only [card_univ,Fintype.card_bool]
    unfold both
    norm_num
  refine le_antisymm (coef_le (both_bounds hw).1 fun S _ hS => ?_) ?_
  · rw [only S hS,v]
  · rw [← v]
    exact price_le Subset.rfl (by simp)

end Recomb
#print axioms Recomb.split_whole
#print axioms Recomb.split_apart
#print axioms Recomb.fair_form
#print axioms Recomb.fair_recomb
#print axioms Recomb.fair_series
#print axioms Recomb.fair_supremum
#print axioms Recomb.both_coef
