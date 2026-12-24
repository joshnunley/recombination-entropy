import Rates
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Theorem 5, entropy production. At strictly positive laws the initial loss
rate of total correlation has two exact forms, and its infimum relative to the
total correlation is the largest exponential rate. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  {w : Partition V → ℝ} {p q : (∀ i, Y i) → ℝ}

/-- Averages of functions of the letters on `S` depend only on the marginal. -/
theorem marg_average {S : Finset V} (h : ∀ y, marg p S y = marg q S y) {g : (∀ i, Y i) → ℝ}
    (hg : ∀ x y, (∀ i ∈ S, x i = y i) → g x = g y) : ∑ y, p y * g y = ∑ y, q y * g y := by
  classical
  let n (y : ∀ i, Y i) : ℝ := ∑ x : ∀ i, Y i, if ∀ i ∈ S, y i = x i then 1 else 0
  have pos (y : ∀ i, Y i) : 0 < n y := by
    refine lt_of_lt_of_le one_pos ?_
    refine le_trans ?_ (single_le_sum (f := fun x : ∀ i, Y i =>
      if ∀ i ∈ S, y i = x i then (1 : ℝ) else 0) (fun _ _ => ite_nonneg zero_le_one le_rfl)
      (mem_univ y))
    simp
  have same (x y : ∀ i, Y i) (e : ∀ i ∈ S, x i = y i) : n x = n y := by
    refine sum_congr rfl fun z _ => ?_
    have : (∀ i ∈ S, x i = z i) ↔ ∀ i ∈ S, y i = z i :=
      forall_congr' fun i => forall_congr' fun hi => by rw [e i hi]
    simp only [this]
  have key (r : (∀ i, Y i) → ℝ) : ∑ y, r y * g y = ∑ x, g x / n x * marg r S x := by
    have e (y : ∀ i, Y i) : r y * g y =
        ∑ x, if ∀ i ∈ S, x i = y i then g x / n x * r y else 0 := by
      have t (x : ∀ i, Y i) : (if ∀ i ∈ S, x i = y i then g x / n x * r y else 0) =
          g y / n y * r y * if ∀ i ∈ S, y i = x i then 1 else 0 := by
        by_cases c : ∀ i ∈ S, x i = y i
        · rw [if_pos c,if_pos fun i hi => (c i hi).symm,hg x y c,same x y c,mul_one]
        · rw [if_neg c,if_neg fun d => c fun i hi => (d i hi).symm,mul_zero]
      simp only [t]
      rw [← mul_sum]
      change _ = g y / n y * r y * n y
      field_simp [(pos y).ne']
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    unfold marg
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [key p,key q]
  simp only [h]

theorem marg_local (p : (∀ i, Y i) → ℝ) (S : Finset V) {x y : ∀ i, Y i}
    (h : ∀ i ∈ S, x i = y i) : marg p S x = marg p S y := by
  classical
  unfold marg
  refine sum_congr rfl fun z _ => ?_
  have : (∀ i ∈ S, x i = z i) ↔ ∀ i ∈ S, y i = z i :=
    forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  simp only [this]

/-- The entropy production at a law. -/
def production (w : Partition V → ℝ) (p : (∀ i, Y i) → ℝ) : ℝ :=
  ∑ P, w P * (KL p (splitLaw P p) + KL (splitLaw P p) p)

theorem marg_pos (pos : ∀ y, 0 < p y) (hp : Prob p) (S : Finset V) (y : ∀ i, Y i) :
    0 < marg p S y := (pos y).trans_le (marg_ge hp S y)

theorem split_pos (pos : ∀ y, 0 < p y) (hp : Prob p) (P : Partition V) (y : ∀ i, Y i) :
    0 < splitLaw P p y := prod_pos fun B _ => marg_pos pos hp B y

theorem kl_expand (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    KL p q = ∑ y, p y * log (p y) - ∑ y, p y * log (q y) := by
  unfold KL
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [log_div (hp y).ne' (hq y).ne']
  ring

/-- Both divergences for one partition, after cancelling the block terms. -/
theorem production_split (pos : ∀ y, 0 < p y) (hp : Prob p) (P : Partition V) :
    KL p (splitLaw P p) + KL (splitLaw P p) p = ∑ y, (p y - splitLaw P p y) * log (p y) := by
  have s := split_pos pos hp P
  have cross : ∑ y, p y * log (splitLaw P p y) = ∑ y, splitLaw P p y * log (splitLaw P p y) := by
    have e (r : (∀ i, Y i) → ℝ) : ∑ y, r y * log (splitLaw P p y) =
        ∑ B ∈ P.parts, ∑ y, r y * log (marg p B y) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [splitLaw,Real.log_prod fun B _ => (marg_pos pos hp B y).ne',mul_sum]
    rw [e,e]
    refine sum_congr rfl fun B hB => ?_
    exact marg_average (fun y => (marg_block hp P hB y).symm)
      fun x y h => by rw [marg_local p B h]
  rw [kl_expand pos s,kl_expand s pos,cross]
  simp only [sub_mul,sum_sub_distrib]
  ring

theorem production_log (hw : Prob w) (pos : ∀ y, 0 < p y) (hp : Prob p) :
    production w p = ∑ y, (p y - recomb w p y) * log (p y) := by
  unfold production
  simp only [production_split pos hp,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,hw.sum,one_mul]
  congr 1
  rw [recomb,sum_mul]
  exact sum_congr rfl fun P _ => by ring

theorem recomb_pos (hw : Prob w) (pos : ∀ y, 0 < p y) (hp : Prob p) (y : ∀ i, Y i) :
    0 < recomb w p y := by
  obtain ⟨P,hP⟩ : ∃ P, 0 < w P := by
    by_contra no
    push Not at no
    have : ∑ P, w P ≤ 0 := sum_nonpos fun P _ => no P
    rw [hw.sum] at this
    linarith
  exact (mul_pos hP (split_pos pos hp P y)).trans_le
    (single_le_sum (f := fun P => w P * splitLaw P p y)
      (fun P _ => mul_nonneg (hw.nn P) (split_pos pos hp P y).le) (mem_univ P))

/-- The second form of the loss rate. -/
theorem production_loss (hw : Prob w) (pos : ∀ y, 0 < p y) (hp : Prob p) :
    production w p = TC p - TC (recomb w p) + KL (recomb w p) p := by
  have r := recomb_pos hw pos hp
  have m : ∀ y, 0 < prodLaw p y := fun y => prod_pos fun i _ => marg_pos pos hp {i} y
  have cross : ∑ y, recomb w p y * log (prodLaw p y) = ∑ y, p y * log (prodLaw p y) := by
    have e (r : (∀ i, Y i) → ℝ) : ∑ y, r y * log (prodLaw p y) =
        ∑ i, ∑ y, r y * log (marg p {i} y) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [prodLaw,Real.log_prod fun i _ => (marg_pos pos hp {i} y).ne',mul_sum]
    rw [e,e]
    exact sum_congr rfl fun i _ => marg_average (recomb_site hw hp i)
      fun x y h => by rw [marg_local p {i} h]
  rw [production_log hw pos hp,TC,TC,prodLaw_recomb hw hp,kl_expand pos m,kl_expand r m,
    kl_expand r pos,cross]
  simp only [sub_mul,sum_sub_distrib]
  ring

/-- The loss rate is at least the fraction `1 - c`. -/
theorem production_ge (hw : Prob w) (pos : ∀ y, 0 < p y) (hp : Prob p) :
    (1 - coef w univ) * TC p ≤ production w p := by
  rw [production_loss hw pos hp]
  have k : 0 ≤ KL (recomb w p) p := (sum_nonneg fun _ _ => sq_nonneg _).trans
    (entropy_lower (prob_recomb hw hp) hp fun y h => ((pos y).ne' h).elim)
  linarith [contract hw hp]

section solutions
variable [Nonempty V] {f : ℝ → (∀ i, Y i) → ℝ}

theorem solution_at (hf : Solves w f) {t : ℝ} (ht : 0 ≤ t) (y : ∀ i, Y i) :
    HasDerivWithinAt (fun t => f t y) (recomb w (f t) y - f t y) (Set.Ici 0) t :=
  hasDerivWithinAt_pi.mp (hf.equation t ht) y

/-- Positivity persists. -/
theorem solution_lower (hw : Prob w) (hf : Solves w f) {t : ℝ} (ht : 0 ≤ t) (y : ∀ i, Y i) :
    exp (-t) * f 0 y ≤ f t y := by
  have d (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => exp t * f t y)
      (exp s * recomb w (f s) y) (Set.Ici 0) s := by
    have h := (Real.hasDerivAt_exp s).hasDerivWithinAt.fun_mul (solution_at hf hs y)
    exact h.congr_deriv (by ring)
  have m : MonotoneOn (fun t => exp t * f t y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (d s hs).continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      exact ((d s hs.le).hasDerivAt (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [((d s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
      exact mul_nonneg (exp_pos _).le ((prob_recomb hw (solution_prob hw hf hs.le)).nn y)
  have h := m (Set.self_mem_Ici) (Set.mem_Ici.mpr ht) ht
  simp only [exp_zero,one_mul] at h
  calc
    _ ≤ exp (-t) * (exp t * f t y) := mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = _ := by rw [← mul_assoc,← exp_add]; simp

theorem solution_pos (hw : Prob w) (hf : Solves w f) (pos : ∀ y, 0 < f 0 y) {t : ℝ} (ht : 0 ≤ t)
    (y : ∀ i, Y i) : 0 < f t y :=
  (mul_pos (exp_pos _) (pos y)).trans_le (solution_lower hw hf ht y)

theorem solution_site (hw : Prob w) (hf : Solves w f) {t : ℝ} (ht : 0 ≤ t) (i : V) (a : Y i) :
    site (f t) i a = site (f 0) i a := by
  refine site_congr (fun i y => ?_) i a
  rw [solution_rep hw hf ht]
  exact recomb_site (prob_flow hw ht) hf.start i y

/-- The loss rate of total correlation along the equation, at every time with a
strictly positive law. -/
theorem solution_production (hw : Prob w) (hf : Solves w f) (pos : ∀ y, 0 < f 0 y) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun t => TC (f t)) (-production w (f t)) (Set.Ici 0) t := by
  have hp := solution_prob hw hf ht
  have fp := solution_pos hw hf pos ht
  have d : HasDerivWithinAt (fun s => ∑ i, ∑ a : Y i, negMulLog (site (f 0) i a) -
      ∑ y, negMulLog (f s y)) (-production w (f t)) (Set.Ici 0) t := by
    have s := HasDerivWithinAt.fun_sum (u := univ) fun y (_ : y ∈ univ) =>
      (hasDerivAt_negMulLog (fp y).ne').comp_hasDerivWithinAt t (solution_at hf ht y)
    refine (s.const_sub (∑ i, ∑ a : Y i, negMulLog (site (f 0) i a))).congr_deriv ?_
    rw [production_log hw fp hp,neg_inj]
    have z : ∑ y, (recomb w (f t) y - f t y) = 0 := by
      rw [sum_sub_distrib,(prob_recomb hw hp).sum,hp.sum,sub_self]
    have e (y : ∀ i, Y i) : (-log (f t y) - 1) * (recomb w (f t) y - f t y) =
        (f t y - recomb w (f t) y) * log (f t y) - (recomb w (f t) y - f t y) := by ring
    simp only [e]
    rw [sum_sub_distrib,z,sub_zero]
  refine d.congr (fun s hs => ?_) ?_
  · rw [tc_corr (solution_prob hw hf hs),corr]
    simp only [solution_site hw hf hs]
  · rw [tc_corr hp,corr]
    simp only [solution_site hw hf ht]

/-- A bound on the loss rate at all positive laws integrates along the
equation. -/
theorem solution_decay (hw : Prob w) {b : ℝ} (hb : ∀ p : (∀ i, Y i) → ℝ, (∀ y, 0 < p y) → Prob p →
      b * TC p ≤ production w p) (hf : Solves w f) (pos : ∀ y, 0 < f 0 y) {t : ℝ} (ht : 0 ≤ t) :
    TC (f t) ≤ exp (-(b * t)) * TC (f 0) := by
  have d (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => exp (b * t) * TC (f t))
      (exp (b * s) * (b * TC (f s) - production w (f s))) (Set.Ici 0) s := by
    have e : HasDerivWithinAt (fun t => exp (b * t)) (exp (b * s) * (b * 1)) (Set.Ici 0) s :=
      (((hasDerivAt_id s).const_mul b).exp).hasDerivWithinAt
    exact (e.fun_mul (solution_production hw hf pos hs)).congr_deriv (by ring)
  have m : AntitoneOn (fun t => exp (b * t) * TC (f t)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs => (d s hs).continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      exact ((d s hs.le).hasDerivAt (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [((d s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr ?_)
      exact hb _ (solution_pos hw hf pos hs.le) (solution_prob hw hf hs.le)
  have h := m (Set.self_mem_Ici) (Set.mem_Ici.mpr ht) ht
  simp only [mul_zero,exp_zero,one_mul] at h
  calc
    _ = exp (-(b * t)) * (exp (b * t) * TC (f t)) := by rw [← mul_assoc,← exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (exp_pos _).le

/-- Theorem 5, the last equality in (10). The infimum of the relative loss rate
over strictly positive inputs is the best exponential rate. -/
theorem production_infimum [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) :
    IsGLB {r | ∃ p : (∀ i, Y i) → ℝ, (∀ y, 0 < p y) ∧ Prob p ∧ 0 < TC p ∧
      production w p / TC p = r} (1 - coef w univ) := by
  constructor
  · rintro _ ⟨p,pos,hp,tc,rfl⟩
    exact (le_div_iff₀ tc).mpr (production_ge hw pos hp)
  · intro b hb
    refine (greatest_rate hV hw).2 fun t ht => ?_
    rw [← coef_flow hw ht]
    refine (positive_supremum (Y := Y) hV (prob_flow hw ht)).2 ?_
    rintro _ ⟨p,pos,hp,tc,rfl⟩
    rw [div_le_iff₀ tc]
    have all (p : (∀ i, Y i) → ℝ) (pos : ∀ y, 0 < p y) (hp : Prob p) :
        b * TC p ≤ production w p := by
      rcases (tc_nonneg hp).eq_or_lt with z | z
      · rw [← z,mul_zero]
        have := production_ge hw pos hp
        rwa [← z,mul_zero] at this
      · exact (le_div_iff₀ z).mp (hb ⟨p,pos,hp,z,rfl⟩)
    have h := solution_decay hw all (flow_solves hw hp)
      (by intro y; simpa only [flow_zero w hp] using pos y) ht
    simpa only [flow_zero w hp] using h

end solutions
end Recomb
#print axioms Recomb.marg_average
#print axioms Recomb.production_split
#print axioms Recomb.production_loss
#print axioms Recomb.solution_lower
#print axioms Recomb.solution_production
#print axioms Recomb.production_infimum
