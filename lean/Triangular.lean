import Lineage

/-! A central limit theorem for rows of independent copies on one finite
alphabet whose law may change from row to row, with a fixed or with a Poisson
number of terms. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Filter Topology MeasureTheory
namespace Recomb
variable {J : Type} [Fintype J] [DecidableEq J] {s : J → ℝ}

/-- Characteristic function of a finite law. -/
def stepChar (s X : J → ℝ) (r : ℝ) : ℂ := ∑ j, (s j : ℂ) * Complex.exp ((r * X j : ℝ) * Complex.I)

theorem stepChar_norm (hs : Prob s) (X : J → ℝ) (r : ℝ) : ‖stepChar s X r‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← hs.sum]
  refine sum_congr rfl fun j _ => ?_
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (hs.nn j)]

/-- Second order expansion with an error controlled by the second moment. -/
theorem stepChar_expand (hs : Prob s) {X : J → ℝ} {r κ : ℝ} (hκ : κ ≤ 1)
    (h : ∀ j, |r * X j| ≤ κ) :
    ‖stepChar s X r - (1 + (r * ∑ j, s j * X j : ℝ) * Complex.I - (r ^ 2 * ∑ j, s j * X j ^ 2 : ℝ) / 2)‖
      ≤ κ * (r ^ 2 * ∑ j, s j * X j ^ 2) := by
  have e : stepChar s X r -
      (1 + (r * ∑ j, s j * X j : ℝ) * Complex.I - (r ^ 2 * ∑ j, s j * X j ^ 2 : ℝ) / 2) =
      ∑ j, (s j : ℂ) * (Complex.exp ((r * X j : ℝ) * Complex.I) -
        (1 + (r * X j : ℝ) * Complex.I - (r * X j : ℝ) ^ 2 / 2)) := by
    have one : ∑ j, (s j : ℂ) = 1 := by rw [← Complex.ofReal_sum,hs.sum,Complex.ofReal_one]
    have t (j : J) : (s j : ℂ) * (Complex.exp ((r * X j : ℝ) * Complex.I) -
        (1 + (r * X j : ℝ) * Complex.I - (r * X j : ℝ) ^ 2 / 2)) =
        s j * Complex.exp ((r * X j : ℝ) * Complex.I) - s j - s j * X j * (r * Complex.I) +
          s j * X j ^ 2 * (r ^ 2 / 2) := by
      push_cast
      ring
    simp only [t,sum_add_distrib,sum_sub_distrib,← sum_mul,one]
    unfold stepChar
    push_cast
    ring
  rw [e,mul_sum,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  let y := r * X j
  have small : ‖(y : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    exact (h j).trans hκ
  have b := Complex.exp_bound small (n := 3) (by norm_num)
  have t : ∑ m ∈ range 3, ((y : ℂ) * Complex.I) ^ m / m.factorial =
      1 + y * Complex.I - (y : ℂ) ^ 2 / 2 := by
    simp only [sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,pow_one,Nat.factorial,
      mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [t,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at b
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hs.nn j)]
  have c : ‖Complex.exp ((y : ℂ) * Complex.I) - (1 + y * Complex.I - (y : ℂ) ^ 2 / 2)‖ ≤
      κ * y ^ 2 := by
    refine b.trans ?_
    have k0 : 0 ≤ κ := (abs_nonneg _).trans (h j)
    have : |y| ^ 3 ≤ κ * y ^ 2 := by
      rw [pow_succ',sq_abs]
      exact mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)
    norm_num [Nat.factorial]
    nlinarith [sq_nonneg y,mul_nonneg k0 (sq_nonneg y)]
  calc
    _ ≤ s j * (κ * y ^ 2) := mul_le_mul_of_nonneg_left c (hs.nn j)
    _ = _ := by simp only [y]; ring

/-- Powers are close to exponentials of the increments. -/
theorem power_exp {a : ℂ} (ha : ‖a‖ ≤ 1) (h : ‖a - 1‖ ≤ 1) (m : ℕ) :
    ‖a ^ m - Complex.exp (m * (a - 1))‖ ≤ m * ‖a - 1‖ ^ 2 := by
  have e1 : ‖Complex.exp (a - 1)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.mpr ?_
    rw [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm a]
  have d : ‖a - Complex.exp (a - 1)‖ ≤ ‖a - 1‖ ^ 2 := by
    rw [norm_sub_rev,show Complex.exp (a - 1) - a = Complex.exp (a - 1) - 1 - (a - 1) by ring]
    exact Complex.norm_exp_sub_one_sub_id_le h
  rw [Complex.exp_nat_mul]
  induction m with
  | zero => simp
  | succ m ih =>
      have t : a ^ (m + 1) - Complex.exp (a - 1) ^ (m + 1) =
          (a ^ m - Complex.exp (a - 1) ^ m) * a +
            Complex.exp (a - 1) ^ m * (a - Complex.exp (a - 1)) := by ring
      rw [t]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_pow]
      have x := mul_le_mul ih ha (norm_nonneg _) ((norm_nonneg _).trans ih)
      have y := mul_le_mul (pow_le_one₀ (norm_nonneg _) e1 (n := m)) d (norm_nonneg _) zero_le_one
      push_cast
      linarith

/-- Mean of the logarithmic weight. -/
def logMean (s : J → ℝ) : ℝ := ∑ j, s j * -Real.log (s j)
/-- Its second moment. -/
def logSquare (s : J → ℝ) : ℝ := ∑ j, s j * Real.log (s j) ^ 2
/-- Its variance. -/
def logVar (s : J → ℝ) : ℝ := ∑ j, s j * (-Real.log (s j) - logMean s) ^ 2

theorem logVar_eq (hs : Prob s) : logVar s = logSquare s - logMean s ^ 2 := by
  have e (j : J) : s j * (-Real.log (s j) - logMean s) ^ 2 =
      s j * Real.log (s j) ^ 2 - 2 * logMean s * (s j * -Real.log (s j)) + logMean s ^ 2 * s j := by
    ring
  unfold logVar
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,hs.sum]
  unfold logSquare
  change _ - 2 * logMean s * logMean s + _ = _
  ring

theorem walk_char (hs : Prob s) (m : ℕ) (u : ℝ) :
    charFun (walk s m) u = stepChar s (fun j => -Real.log (s j)) u ^ m := by
  rw [charFun_apply_real,walk_integral hs,stepChar,Fintype.sum_pow]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,← Complex.exp_sum,pathWeight,Complex.real_smul,Complex.ofReal_prod]
  congr 2
  rw [pathSum]
  push_cast
  rw [mul_sum,sum_mul]

theorem poisson_char (hs : Prob s) (t : NNReal) (u : ℝ) : charFun (poissonWalk s t) u =
    Complex.exp (t * (stepChar s (fun j => -Real.log (s j)) u - 1)) := by
  have := poisson_prob hs t
  rw [charFun_apply_real]
  have i : Integrable (fun z : ℝ => Complex.exp (u * z * Complex.I)) (poissonWalk s t) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have h := poisson_integral hs t i
  have c (k : ℕ) := walk_char hs k u
  simp only [charFun_apply_real] at c
  simp only [c] at h
  refine h.unique ?_
  have e := (NormedSpace.expSeries_div_hasSum_exp
    ((t : ℂ) * stepChar s (fun j => -Real.log (s j)) u)).mul_left (Complex.exp (-t))
  rw [← Complex.exp_eq_exp_ℂ,← Complex.exp_add] at e
  have f (k : ℕ) : (Real.exp (-t) * t ^ k / k.factorial) •
      stepChar s (fun j => -Real.log (s j)) u ^ k = Complex.exp (-t) *
        ((t * stepChar s (fun j => -Real.log (s j)) u) ^ k / k.factorial) := by
    rw [mul_pow,Complex.real_smul]
    push_cast
    ring
  have g : (t : ℂ) * (stepChar s (fun j => -Real.log (s j)) u - 1) =
      -t + t * stepChar s (fun j => -Real.log (s j)) u := by ring
  simp only [f]
  rw [g]
  exact e

section rows
variable {q : ℕ → J → ℝ} {c τ K : ℕ → ℝ} {x : ℝ} {σ : NNReal}

theorem center_char (s : J → ℝ) (h r : ℝ) : stepChar s (fun j => -Real.log (s j)) r =
    Complex.exp ((r * h : ℝ) * Complex.I) * stepChar s (fun j => -Real.log (s j) - h) r := by
  unfold stepChar
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The increments of the characteristic function, multiplied by the number of
terms, tend to the Gaussian exponent. -/
theorem increments {X : ℕ → J → ℝ} (hq : ∀ n, Prob (q n)) {m : ℕ → ℝ}
    (hτ : ∀ᶠ n in atTop, 0 < τ n) (hK : ∀ᶠ n in atTop, ∀ j, |X n j| ≤ K n)
    (small : Tendsto (fun n => K n / τ n) atTop (𝓝 0))
    (second : Tendsto (fun n => m n * (∑ j, q n j * X n j ^ 2) / τ n ^ 2) atTop (𝓝 σ)) (u : ℝ) :
    Tendsto (fun n => (m n : ℂ) * (stepChar (q n) (X n) (u / τ n) - 1 -
      (u / τ n * ∑ j, q n j * X n j : ℝ) * Complex.I)) atTop (𝓝 (-(((σ : ℝ) : ℂ) * u ^ 2 / 2))) := by
  let b (n : ℕ) : ℝ := m n * (∑ j, q n j * X n j ^ 2) / τ n ^ 2
  have err : Tendsto (fun n => (m n : ℂ) * (stepChar (q n) (X n) (u / τ n) -
      (1 + (u / τ n * ∑ j, q n j * X n j : ℝ) * Complex.I -
        ((u / τ n) ^ 2 * ∑ j, q n j * X n j ^ 2 : ℝ) / 2))) atTop (𝓝 0) := by
    have lim : Tendsto (fun n => |u| * (K n / τ n) * (u ^ 2 * |b n|)) atTop (𝓝 0) := by
      have := (small.const_mul |u|).mul ((second.abs).const_mul (u ^ 2))
      rwa [mul_zero,zero_mul] at this
    have k1 : ∀ᶠ n in atTop, |u| * (K n / τ n) ≤ 1 := by
      have := small.const_mul |u|
      rw [mul_zero] at this
      exact (this.eventually_lt_const one_pos).mono fun n h => h.le
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [hτ,hK,k1] with n tp hn k
    have bound (j : J) : |u / τ n * X n j| ≤ |u| * (K n / τ n) := by
      rw [abs_mul,abs_div,abs_of_pos tp,div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hn j) tp.le) (abs_nonneg u)
    have e := stepChar_expand (hq n) k bound
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans (le_of_eq ?_)
    have nn : 0 ≤ ∑ j, q n j * X n j ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg ((hq n).nn j) (sq_nonneg _)
    simp only [b]
    rw [abs_div,abs_mul,abs_of_nonneg nn,abs_of_pos (by positivity : 0 < τ n ^ 2)]
    field_simp
  have main : Tendsto (fun n => -((b n : ℂ) * u ^ 2 / 2)) atTop (𝓝 (-(((σ : ℝ) : ℂ) * u ^ 2 / 2))) := by
    have : Tendsto (fun n => (b n : ℂ)) atTop (𝓝 ((σ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp second
    exact ((this.mul_const _).div_const _).neg
  have sum := err.add main
  rw [zero_add] at sum
  refine sum.congr fun n => ?_
  simp only [b]
  push_cast
  ring

/-- Fixed number of terms. -/
theorem fixed_limit (hq : ∀ n, Prob (q n)) {m : ℕ → ℕ} (hτ : ∀ᶠ n in atTop, 0 < τ n)
    (hK : ∀ᶠ n in atTop, ∀ j, |-Real.log (q n j) - logMean (q n)| ≤ K n)
    (small : Tendsto (fun n => K n / τ n) atTop (𝓝 0))
    (first : Tendsto (fun n => (m n * logMean (q n) - c n) / τ n) atTop (𝓝 x))
    (second : Tendsto (fun n => m n * logVar (q n) / τ n ^ 2) atTop (𝓝 σ)) (u : ℝ) :
    Tendsto (fun n => Complex.exp (-(u * c n / τ n : ℝ) * Complex.I) *
      charFun (walk (q n) (m n)) (u / τ n)) atTop
      (𝓝 (Complex.exp (u * x * Complex.I - σ * u ^ 2 / 2))) := by
  let X (n : ℕ) (j : J) : ℝ := -Real.log (q n j) - logMean (q n)
  let a (n : ℕ) : ℂ := stepChar (q n) (X n) (u / τ n)
  have mean (n : ℕ) : ∑ j, q n j * X n j = 0 := by
    simp only [X,mul_sub,sum_sub_distrib,← sum_mul,(hq n).sum,one_mul]
    exact sub_self _
  have inc := increments (X := X) (m := fun n => (m n : ℝ)) hq hτ hK small second u
  simp only [mean,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero,Complex.ofReal_natCast] at inc
  have one : Tendsto (fun n => a n - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => 2 * (|u| * (K n / τ n))) ?_ ?_
    · have k1 : ∀ᶠ n in atTop, |u| * (K n / τ n) ≤ 1 := by
        have := small.const_mul |u|
        rw [mul_zero] at this
        exact (this.eventually_lt_const one_pos).mono fun n h => h.le
      filter_upwards [hτ,hK,k1] with n tp hn k
      have e : a n - 1 = ∑ j, (q n j : ℂ) *
          (Complex.exp ((u / τ n * X n j : ℝ) * Complex.I) - 1) := by
        simp only [mul_sub,mul_one,sum_sub_distrib,← Complex.ofReal_sum,(hq n).sum,
          Complex.ofReal_one]
        rfl
      rw [e]
      refine (norm_sum_le _ _).trans ?_
      have pt (j : J) : ‖(q n j : ℂ) * (Complex.exp ((u / τ n * X n j : ℝ) * Complex.I) - 1)‖ ≤
          q n j * (2 * (|u| * (K n / τ n))) := by
        have bound : |u / τ n * X n j| ≤ |u| * (K n / τ n) := by
          rw [abs_mul,abs_div,abs_of_pos tp,div_mul_eq_mul_div,mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hn j) tp.le) (abs_nonneg u)
        have size : ‖((u / τ n * X n j : ℝ) : ℂ) * Complex.I‖ ≤ |u| * (K n / τ n) := by
          rwa [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ((hq n).nn j)]
        refine mul_le_mul_of_nonneg_left ?_ ((hq n).nn j)
        exact (Complex.norm_exp_sub_one_le (size.trans k)).trans (by linarith)
      refine (sum_le_sum fun j _ => pt j).trans (le_of_eq ?_)
      rw [← sum_mul,(hq n).sum,one_mul]
    · have := (small.const_mul |u|).const_mul 2
      rwa [mul_zero,mul_zero] at this
  have pow : Tendsto (fun n => a n ^ m n) atTop (𝓝 (Complex.exp (-(((σ : ℝ) : ℂ) * u ^ 2 / 2)))) := by
    have ex := (Complex.continuous_exp.tendsto _).comp inc
    have d : Tendsto (fun n => a n ^ m n - Complex.exp (m n * (a n - 1))) atTop (𝓝 0) := by
      have lim := inc.norm.mul one.norm
      rw [norm_zero,mul_zero] at lim
      refine squeeze_zero_norm' ?_ lim
      have near : ∀ᶠ n in atTop, ‖a n - 1‖ ≤ 1 := by
        have := one.norm
        rw [norm_zero] at this
        exact (this.eventually_lt_const one_pos).mono fun n h => h.le
      filter_upwards [near] with n hn
      refine (power_exp (stepChar_norm (hq n) _ _) hn (m n)).trans (le_of_eq ?_)
      rw [norm_mul,Complex.norm_natCast]
      simp only [a]
      ring
    have := d.add ex
    rw [zero_add] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply,a]
    ring
  have phase : Tendsto (fun n => Complex.exp (u * ((m n * logMean (q n) - c n) / τ n : ℝ) *
      Complex.I)) atTop (𝓝 (Complex.exp (u * x * Complex.I))) := by
    have : Tendsto (fun n => (((m n * logMean (q n) - c n) / τ n : ℝ) : ℂ)) atTop (𝓝 (x : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp first
    exact (Complex.continuous_exp.tendsto _).comp ((this.const_mul _).mul_const _)
  have fin := phase.mul pow
  rw [← Complex.exp_add,← sub_eq_add_neg] at fin
  refine fin.congr fun n => ?_
  rw [walk_char (hq n),center_char (q n) (logMean (q n)),mul_pow,← Complex.exp_nat_mul,← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Poisson number of terms. -/
theorem poisson_limit (hq : ∀ n, Prob (q n)) {t : ℕ → NNReal} (hτ : ∀ᶠ n in atTop, 0 < τ n)
    (hK : ∀ᶠ n in atTop, ∀ j, |-Real.log (q n j)| ≤ K n)
    (small : Tendsto (fun n => K n / τ n) atTop (𝓝 0))
    (first : Tendsto (fun n => (t n * logMean (q n) - c n) / τ n) atTop (𝓝 x))
    (second : Tendsto (fun n => t n * logSquare (q n) / τ n ^ 2) atTop (𝓝 σ)) (u : ℝ) :
    Tendsto (fun n => Complex.exp (-(u * c n / τ n : ℝ) * Complex.I) *
      charFun (poissonWalk (q n) (t n)) (u / τ n)) atTop
      (𝓝 (Complex.exp (u * x * Complex.I - σ * u ^ 2 / 2))) := by
  have sq (n : ℕ) : ∑ j, q n j * (-Real.log (q n j)) ^ 2 = logSquare (q n) :=
    sum_congr rfl fun j _ => by rw [neg_sq]
  have inc := increments (X := fun n j => -Real.log (q n j)) (m := fun n => (t n : ℝ)) hq hτ hK small
    (by simpa only [sq] using second) u
  have phase : Tendsto (fun n => u * (((t n * logMean (q n) - c n) / τ n : ℝ) : ℂ) *
      Complex.I) atTop (𝓝 (u * x * Complex.I)) := by
    have : Tendsto (fun n => (((t n * logMean (q n) - c n) / τ n : ℝ) : ℂ)) atTop (𝓝 (x : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp first
    exact (this.const_mul _).mul_const _
  have fin := (Complex.continuous_exp.tendsto _).comp (phase.add inc)
  rw [← sub_eq_add_neg] at fin
  refine fin.congr fun n => ?_
  rw [poisson_char (hq n),← Complex.exp_add,Function.comp_apply]
  congr 1
  change _ + (t n : ℂ) * (_ - 1 - (u / τ n * logMean (q n) : ℝ) * Complex.I) = _
  push_cast
  ring

end rows
end Recomb
#print axioms Recomb.stepChar_expand
#print axioms Recomb.power_exp
#print axioms Recomb.walk_char
#print axioms Recomb.poisson_char
#print axioms Recomb.fixed_limit
#print axioms Recomb.poisson_limit
