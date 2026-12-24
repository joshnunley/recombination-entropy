import Triangular

/-! Theorem 6, the limits for many sites, with near-equal parent weights. The
number of sites is `N k`, tending to infinity along the sequence. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace Recomb
variable {J : Type} [Fintype J] [DecidableEq J] {s : J → ℝ} {q : ℕ → J → ℝ} {N : ℕ → ℕ} {x : ℝ}

theorem discrete_form (hs : Prob s) (pos : ∀ j, 0 < s j) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    discreteProfile (parents (Fin n) s) m =
      (n : ℝ) / (n - 1) * ∫ z, bracket n (Real.exp (-z)) ∂walk s m := by
  have h := (lineage_discrete (V := Fin n) (by rwa [Fintype.card_fin]) hs pos m).2
  rw [Fintype.card_fin] at h
  exact h

theorem continuous_form (hs : Prob s) (pos : ∀ j, 0 < s j) {n : ℕ} (hn : 2 ≤ n) (t : NNReal) :
    flowProfile (parents (Fin n) s) t =
      (n : ℝ) / (n - 1) * ∫ z, bracket n (Real.exp (-z)) ∂poissonWalk s t := by
  have h := (lineage_continuous (V := Fin n) (by rwa [Fintype.card_fin]) hs pos t).2
  rw [Fintype.card_fin] at h
  exact h

theorem logVar_nonneg (hs : Prob s) : 0 ≤ logVar s :=
  sum_nonneg fun j _ => mul_nonneg (hs.nn j) (sq_nonneg _)

theorem logVar_pos (hs : Prob s) (pos : ∀ j, 0 < s j) (ne : ∃ i j, s i ≠ s j) : 0 < logVar s := by
  refine lt_of_le_of_ne (logVar_nonneg hs) fun z => ?_
  have all := (sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hs.nn j) (sq_nonneg (-Real.log (s j) - logMean s))).mp z.symm
  have e (j : J) : -Real.log (s j) = logMean s := by
    have := (mul_eq_zero.mp (all j (mem_univ j))).resolve_left (pos j).ne'
    have := (pow_eq_zero_iff two_ne_zero).mp this
    linarith
  obtain ⟨i,j,h⟩ := ne
  exact h (Real.log_injOn_pos (pos i) (pos j) (by linarith [e i,e j]))

theorem logSquare_pos [Nontrivial J] (hs : Prob s) (pos : ∀ j, 0 < s j) : 0 < logSquare s := by
  obtain ⟨i,j,ij⟩ := exists_pair_ne J
  have two : s i + s j ≤ 1 := by
    rw [← hs.sum,← sum_pair ij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hs.nn k
  have l : Real.log (s i) < 0 := Real.log_neg (pos i) (by linarith [pos j])
  exact (mul_pos (pos i) (sq_pos_of_neg l)).trans_le
    (single_le_sum (f := fun j => s j * Real.log (s j) ^ 2)
      (fun j _ => mul_nonneg (hs.nn j) (sq_nonneg _)) (mem_univ i))

/-- In the transition window the time tends to infinity. -/
theorem window_large (hN : Tendsto N atTop atTop) {t : ℕ → ℝ} {h b : ℝ} (hb : 0 < b)
    (ht : ∀ᶠ k in atTop, 0 < t k)
    (lim : Tendsto (fun k => (t k * h - Real.log (N k)) / √(t k * b)) atTop (𝓝 x)) :
    Tendsto (fun k => √(t k * b)) atTop atTop := by
  have logs : Tendsto (fun k => Real.log (N k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have low := lim.eventually_const_lt (by linarith [neg_abs_le x] : -(|x| + 1) < x)
  rw [tendsto_atTop]
  intro M
  filter_upwards [ht,low,logs.eventually_gt_atTop (M ^ 2 * |h| / b + M * (|x| + 1))]
    with k tp lo big
  by_contra no
  rw [not_le] at no
  let T := √(t k * b)
  have T0 : 0 < T := Real.sqrt_pos.mpr (mul_pos tp hb)
  have TT : T ^ 2 = t k * b := Real.sq_sqrt (mul_pos tp hb).le
  have y : -(|x| + 1) * T < t k * h - Real.log (N k) := (lt_div_iff₀ T0).mp lo
  have z : t k = T ^ 2 / b := by rw [TT]; field_simp
  have w : t k * h ≤ M ^ 2 * |h| / b := by
    calc
      _ ≤ t k * |h| := mul_le_mul_of_nonneg_left (le_abs_self h) tp.le
      _ = T ^ 2 * |h| / b := by rw [z]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ T0.le no.le 2) (abs_nonneg h)) hb.le
  have v : (|x| + 1) * T ≤ M * (|x| + 1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right no.le (by positivity)
  linarith

/-- The normal limit in discrete time, with parent weights that may vary. -/
theorem normal_discrete (hN : Tendsto N atTop atTop) (hq : ∀ k, Prob (q k))
    (pos : ∀ k j, 0 < q k j) {m : ℕ → ℕ} {K : ℕ → ℝ}
    (hK : ∀ᶠ k in atTop, ∀ j, |-Real.log (q k j) - logMean (q k)| ≤ K k)
    (small : Tendsto (fun k => K k / √(m k * logVar (q k))) atTop (𝓝 0))
    (large : Tendsto (fun k => √(m k * logVar (q k))) atTop atTop)
    (lim : Tendsto (fun k => (m k * logMean (q k) - Real.log (N k)) / √(m k * logVar (q k))) atTop
      (𝓝 x)) :
    Tendsto (fun k => discreteProfile (parents (Fin (N k)) (q k)) (m k)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-x))) := by
  have inst (k : ℕ) := walk_prob (hq k) (m k)
  have second : Tendsto (fun k => m k * logVar (q k) / √(m k * logVar (q k)) ^ 2) atTop
      (𝓝 ((1 : NNReal) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [large.eventually_gt_atTop 0] with k hk
    have p := Real.sqrt_pos.mp hk
    rw [Real.sq_sqrt p.le,div_self p.ne',NNReal.coe_one]
  have st := step_limit large
    (fixed_limit hq (large.eventually_gt_atTop 0) hK small lim second)
  refine (finite_profile hN (fun k => walk_nonneg (hq k) (m k)) st).congr' ?_
  filter_upwards [hN.eventually_ge_atTop 2] with k hk
  exact (discrete_form (hq k) (pos k) hk (m k)).symm

/-- Theorem 6, item 1. Fixed unequal weights in discrete time. -/
theorem unequal_limit (hN : Tendsto N atTop atTop) (hs : Prob s) (pos : ∀ j, 0 < s j)
    (ne : ∃ i j, s i ≠ s j) {m : ℕ → ℕ} (hm : ∀ᶠ k in atTop, 0 < m k)
    (lim : Tendsto (fun k => (m k * logMean s - Real.log (N k)) / √(m k * logVar s)) atTop (𝓝 x)) :
    Tendsto (fun k => discreteProfile (parents (Fin (N k)) s) (m k)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-x))) := by
  have large := window_large hN (logVar_pos hs pos ne)
    (hm.mono fun k h => (Nat.cast_pos (α := ℝ)).mpr h) lim
  refine normal_discrete (q := fun _ => s) (K := fun _ => ∑ j, |-Real.log (s j) - logMean s|) hN
    (fun _ => hs) (fun _ => pos) (Eventually.of_forall fun _ j => ?_)
    (tendsto_const_nhds.div_atTop large) large lim
  exact single_le_sum (f := fun j => |-Real.log (s j) - logMean s|) (fun _ _ => abs_nonneg _)
    (mem_univ j)

theorem continuous_limit' [Nontrivial J] (hN : Tendsto N atTop atTop) (hs : Prob s)
    (pos : ∀ j, 0 < s j) {t : ℕ → NNReal} (ht : ∀ᶠ k in atTop, 0 < (t k : ℝ))
    (lim : Tendsto (fun k => (t k * logMean s - Real.log (N k)) / √(t k * logSquare s)) atTop
      (𝓝 x)) :
    Tendsto (fun k => flowProfile (parents (Fin (N k)) s) (t k)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-x))) := by
  have inst (k : ℕ) := poisson_prob hs (t k)
  have large := window_large hN (logSquare_pos hs pos) ht lim
  have second : Tendsto (fun k => t k * logSquare s / √(t k * logSquare s) ^ 2) atTop
      (𝓝 ((1 : NNReal) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [large.eventually_gt_atTop 0] with k hk
    have p := Real.sqrt_pos.mp hk
    rw [Real.sq_sqrt p.le,div_self p.ne',NNReal.coe_one]
  have st := step_limit large (poisson_limit (q := fun _ => s) (K := fun _ => ∑ j, |-Real.log (s j)|)
    (fun _ => hs) (large.eventually_gt_atTop 0) (Eventually.of_forall fun _ j =>
      single_le_sum (f := fun j => |-Real.log (s j)|) (fun _ _ => abs_nonneg _) (mem_univ j))
    (tendsto_const_nhds.div_atTop large) lim second)
  refine (finite_profile hN (fun k => poisson_nonneg hs (t k)) st).congr' ?_
  filter_upwards [hN.eventually_ge_atTop 2] with k hk
  exact (continuous_form hs pos hk (t k)).symm

/-- Theorem 6, item 2. Fixed weights in continuous time, equal or not. -/
theorem continuous_limit [Nontrivial J] (hN : Tendsto N atTop atTop) (hs : Prob s)
    (pos : ∀ j, 0 < s j) {t : ℕ → ℝ} (ht : ∀ᶠ k in atTop, 0 < t k)
    (lim : Tendsto (fun k => (t k * logMean s - Real.log (N k)) / √(t k * logSquare s)) atTop
      (𝓝 x)) :
    Tendsto (fun k => flowProfile (parents (Fin (N k)) s) (t k)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-x))) := by
  have e : ∀ᶠ k in atTop, ((t k).toNNReal : ℝ) = t k :=
    ht.mono fun k h => Real.coe_toNNReal _ h.le
  have r := continuous_limit' (t := fun k => (t k).toNNReal) hN hs pos
    ((e.and ht).mono fun k h => by rw [h.1]; exact h.2)
    (lim.congr' (e.mono fun k h => by simp only [h]))
  exact r.congr' (e.mono fun k h => by rw [h])

/-- Equal parent weights. -/
def equalParents (J : Type) [Fintype J] : J → ℝ := fun _ => 1 / Fintype.card J

section equal
variable [Nonempty J]

theorem prob_equal : Prob (equalParents J) := by
  have pos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => by unfold equalParents; positivity,?_⟩
  simp only [equalParents,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem equal_pos (j : J) : 0 < equalParents J j := by
  have pos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  unfold equalParents
  positivity

theorem equal_form {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    discreteProfile (parents (Fin n) (equalParents J)) m =
      (n : ℝ) / (n - 1) * bracket n ((1 / Fintype.card J : ℝ) ^ m) := by
  rw [discrete_form prob_equal equal_pos hn,walk_integral prob_equal]
  congr 1
  have e (y : Fin m → J) : pathWeight (equalParents J) y = (1 / Fintype.card J : ℝ) ^ m := by
    simp [pathWeight,equalParents]
  simp only [exp_path prob_equal equal_pos]
  have f (y : Fin m → J) : bracket n (pathWeight (equalParents J) y) =
      bracket n ((1 / Fintype.card J : ℝ) ^ m) := by rw [e]
  simp only [f]
  rw [← sum_smul,weight_sum prob_equal,one_smul]

/-- Theorem 6, item 3, with the finite endpoints. -/
theorem equal_limit (hN : Tendsto N atTop atTop) {m : ℕ → ℕ} {a : ℝ}
    (lim : Tendsto (fun k => (N k : ℝ) / (Fintype.card J : ℝ) ^ m k) atTop (𝓝 a)) :
    Tendsto (fun k => discreteProfile (parents (Fin (N k)) (equalParents J)) (m k)) atTop
      (𝓝 (occ a)) := by
  have cp : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have c1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  obtain ⟨inv,fac⟩ := size_factor hN
  have z (k : ℕ) : (N k : ℝ) * (1 / Fintype.card J) ^ m k = N k / (Fintype.card J : ℝ) ^ m k := by
    rw [one_div,inv_pow,div_eq_mul_inv]
  have ev : ∀ᶠ k in atTop, 0 < (N k : ℝ) / (Fintype.card J : ℝ) ^ m k := by
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have : (0 : ℝ) < N k := by exact_mod_cast hk
    positivity
  have main : Tendsto (fun k => occ ((N k : ℝ) / (Fintype.card J : ℝ) ^ m k)) atTop (𝓝 (occ a)) := by
    have a0 : 0 ≤ a := ge_of_tendsto lim (ev.mono fun k h => h.le)
    rcases a0.eq_or_lt with rfl | ap
    · rw [occ,if_pos rfl]
      have half := lim.div_const 2
      rw [zero_div] at half
      exact squeeze_zero' (ev.mono fun k h => (occ_bounds h).1)
        (ev.mono fun k h => (occ_bounds h).2.2.2) half
    · exact (occ_continuous ap).tendsto.comp lim
  have diff : Tendsto (fun k => bracket (N k) ((1 / Fintype.card J : ℝ) ^ m k) -
      occ ((N k : ℝ) / (Fintype.card J : ℝ) ^ m k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ inv
    filter_upwards [hN.eventually_ge_atTop 2] with k hk
    rw [← z k,Real.norm_eq_abs]
    exact bracket_close (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one cp).mpr c1)) hk
  have t := fac.mul (diff.add main)
  simp only [zero_add,one_mul,sub_add_cancel] at t
  refine t.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 2] with k hk
  exact (equal_form hk (m k)).symm

/-- Theorem 6, item 3, the infinite endpoint. -/
theorem equal_infinite (hN : Tendsto N atTop atTop) {m : ℕ → ℕ}
    (lim : Tendsto (fun k => (N k : ℝ) / (Fintype.card J : ℝ) ^ m k) atTop atTop) :
    Tendsto (fun k => discreteProfile (parents (Fin (N k)) (equalParents J)) (m k)) atTop
      (𝓝 1) := by
  have cp : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have c1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have z (k : ℕ) : (N k : ℝ) * (1 / Fintype.card J) ^ m k = N k / (Fintype.card J : ℝ) ^ m k := by
    rw [one_div,inv_pow,div_eq_mul_inv]
  have br : Tendsto (fun k => bracket (N k) ((1 / Fintype.card J : ℝ) ^ m k)) atTop (𝓝 1) := by
    have low : Tendsto (fun k => 1 - 1 / ((N k : ℝ) / (Fintype.card J : ℝ) ^ m k)) atTop (𝓝 1) := by
      have := (tendsto_inv_atTop_zero.comp lim).const_sub 1
      simpa only [sub_zero,Function.comp_def,one_div] using this
    have both (k : ℕ) (hk : 0 < N k) := tails (p := (1 / Fintype.card J : ℝ) ^ m k) (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one cp).mpr c1)) hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
    · filter_upwards [hN.eventually_gt_atTop 0] with k hk
      rw [← z k]
      exact (le_max_right _ _).trans (both k hk).1
    · filter_upwards [hN.eventually_gt_atTop 0] with k hk
      exact (both k hk).2.trans (min_le_left _ _)
  have t := (size_factor hN).2.mul br
  rw [one_mul] at t
  refine t.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 2] with k hk
  exact (equal_form hk (m k)).symm

/-- Weights tending to equal ones have centered logarithms tending to zero. -/
theorem near_centered (near : ∀ j, Tendsto (fun k => q k j) atTop (𝓝 (1 / Fintype.card J))) :
    Tendsto (fun k => ∑ j, |-Real.log (q k j) - logMean (q k)|) atTop (𝓝 0) := by
  have cp : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  let l : ℝ := -Real.log (1 / Fintype.card J)
  have logs (j : J) : Tendsto (fun k => -Real.log (q k j)) atTop (𝓝 l) :=
    ((Real.continuousAt_log (by positivity)).tendsto.comp (near j)).neg
  have mean : Tendsto (fun k => logMean (q k)) atTop (𝓝 l) := by
    have := tendsto_finsetSum univ fun j (_ : j ∈ univ) => (near j).mul (logs j)
    have e : ∑ _j : J, 1 / (Fintype.card J : ℝ) * l = l := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      field_simp
    rwa [e] at this
  have := tendsto_finsetSum univ fun j (_ : j ∈ univ) => ((logs j).sub mean).abs
  simpa only [sub_self,abs_zero,sum_const_zero] using this

/-- Near-equal weights with a finite limiting variance, formula (15). -/
theorem near_equal (hN : Tendsto N atTop atTop) (hq : ∀ k, Prob (q k)) (pos : ∀ k j, 0 < q k j)
    (near : ∀ j, Tendsto (fun k => q k j) atTop (𝓝 (1 / Fintype.card J))) {m : ℕ → ℕ} {σ : ℝ}
    (first : Tendsto (fun k => m k * logMean (q k) - Real.log (N k)) atTop (𝓝 x))
    (second : Tendsto (fun k => m k * logVar (q k)) atTop (𝓝 (σ ^ 2))) :
    Tendsto (fun k => discreteProfile (parents (Fin (N k)) (q k)) (m k)) atTop
      (𝓝 (∫ y, occ (Real.exp (-x - σ * y)) ∂gaussianReal 0 1)) := by
  have inst (k : ℕ) := walk_prob (hq k) (m k)
  let v : NNReal := ⟨σ ^ 2,sq_nonneg σ⟩
  have second' : Tendsto (fun k => m k * logVar (q k)) atTop (𝓝 (v : ℝ)) := second
  have ch := fixed_limit (τ := fun _ => 1) (σ := v) (x := x) (c := fun k => Real.log (N k))
    (m := m) hq (Eventually.of_forall fun _ => one_pos)
    (K := fun k => ∑ j, |-Real.log (q k j) - logMean (q k)|) (Eventually.of_forall fun k j =>
      single_le_sum (f := fun j => |-Real.log (q k j) - logMean (q k)|)
        (fun _ _ => abs_nonneg _) (mem_univ j))
    (by simpa only [div_one] using near_centered near) (by simpa only [div_one] using first)
    (by simpa only [one_pow,div_one] using second')
  have av := average_limit ch
  have value : ∫ y, limitProfile y ∂gaussianReal x v =
      ∫ y, occ (Real.exp (-x - σ * y)) ∂gaussianReal 0 1 := by
    have g : (gaussianReal 0 1).map (fun y => x + σ * y) = gaussianReal x v := by
      have a := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
      have b := gaussianReal_map_const_add (μ := σ * 0) (v := .mk (σ ^ 2) (sq_nonneg _) * 1) x
      rw [← a,Measure.map_map (by fun_prop) (by fun_prop),mul_zero,zero_add,mul_one] at b
      exact b
    rw [← g,integral_map (by fun_prop) limitProfile_continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [limitProfile]
    congr 2
    ring
  rw [value] at av
  refine (finite_profile hN (fun k => walk_nonneg (hq k) (m k)) av).congr' ?_
  filter_upwards [hN.eventually_ge_atTop 2] with k hk
  exact (discrete_form (hq k) (pos k) hk (m k)).symm

/-- Near-equal weights with diverging variance. -/
theorem near_normal (hN : Tendsto N atTop atTop) (hq : ∀ k, Prob (q k)) (pos : ∀ k j, 0 < q k j)
    (near : ∀ j, Tendsto (fun k => q k j) atTop (𝓝 (1 / Fintype.card J))) {m : ℕ → ℕ}
    (large : Tendsto (fun k => m k * logVar (q k)) atTop atTop)
    (lim : Tendsto (fun k => (m k * logMean (q k) - Real.log (N k)) / √(m k * logVar (q k))) atTop
      (𝓝 x)) :
    Tendsto (fun k => discreteProfile (parents (Fin (N k)) (q k)) (m k)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-x))) := by
  have root := Real.tendsto_sqrt_atTop.comp large
  exact normal_discrete (K := fun k => ∑ j, |-Real.log (q k j) - logMean (q k)|) hN hq pos
    (Eventually.of_forall fun k j =>
      single_le_sum (f := fun j => |-Real.log (q k j) - logMean (q k)|)
        (fun _ _ => abs_nonneg _) (mem_univ j)) ((near_centered near).div_atTop root) root lim

end equal

/-- Two equal weights and `2 ^ m` sites after `m` generations. -/
theorem binary_limit : Tendsto (fun m : ℕ => discreteProfile
    (parents (Fin (2 ^ m)) (equalParents Bool)) m) atTop (𝓝 (Real.exp (-1))) := by
  have h := equal_limit (J := Bool) (N := fun m => 2 ^ m) (m := fun m => m) (a := 1)
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) (by
      have e (m : ℕ) : ((2 ^ m : ℕ) : ℝ) / (Fintype.card Bool : ℝ) ^ m = 1 := by
        rw [Fintype.card_bool]
        push_cast
        exact div_self (by positivity)
      simp only [e]
      exact tendsto_const_nhds)
  have v : occ 1 = Real.exp (-1) := by
    rw [occ,if_neg one_ne_zero]
    ring
  rwa [v] at h

/-- Two equal weights in continuous time have their transition at
`log n / log 2`. -/
theorem binary_transition (hN : Tendsto N atTop atTop) {t : ℕ → ℝ} (ht : ∀ᶠ k in atTop, 0 < t k)
    (lim : Tendsto (fun k => (t k - Real.log (N k) / Real.log 2) / √(t k)) atTop (𝓝 x)) :
    Tendsto (fun k => flowProfile (parents (Fin (N k)) (equalParents Bool)) (t k)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-x))) := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  have s2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div,Real.log_inv]
  have h1 : logMean (equalParents Bool) = Real.log 2 := by
    simp only [logMean,equalParents,Fintype.card_bool,Nat.cast_ofNat,Fintype.sum_bool,s2]
    ring
  have h2 : logSquare (equalParents Bool) = Real.log 2 ^ 2 := by
    simp only [logSquare,equalParents,Fintype.card_bool,Nat.cast_ofNat,Fintype.sum_bool,s2]
    ring
  refine continuous_limit hN prob_equal equal_pos ht (lim.congr' ?_)
  filter_upwards [ht] with k hk
  have r : 0 < √(t k) := Real.sqrt_pos.mpr hk
  rw [h1,h2,Real.sqrt_mul hk.le,Real.sqrt_sq l.le]
  field_simp

end Recomb
#print axioms Recomb.unequal_limit
#print axioms Recomb.continuous_limit
#print axioms Recomb.equal_limit
#print axioms Recomb.equal_infinite
#print axioms Recomb.near_equal
#print axioms Recomb.near_normal
#print axioms Recomb.binary_limit
#print axioms Recomb.binary_transition
