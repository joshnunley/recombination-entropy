import Spectral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Discarding a tensor factor cannot increase relative entropy. Each trial
matrix of the smaller problem is also a trial matrix of the larger one. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix Filter Topology
open scoped Kronecker
namespace Recomb.Quantum
variable {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- Partial trace over the second factor. -/
def ptr (r : Matrix (n × c) (n × c) ℂ) : Matrix n n ℂ := fun i j => ∑ x, r (i,x) (j,x)

theorem trace_ptr (r : Matrix (n × c) (n × c) ℂ) (Y : Matrix n n ℂ) :
    trace (r * (Y ⊗ₖ (1 : Matrix c c ℂ))) = trace (ptr r * Y) := by
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    one_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,ptr,sum_mul]
  exact sum_congr rfl fun i _ => sum_comm

theorem gain_ptr (r s : Matrix (n × c) (n × c) ℂ) (Y : Matrix n n ℂ) (t : ℝ) :
    gain r s (Y ⊗ₖ (1 : Matrix c c ℂ)) t = gain (ptr r) (ptr s) Y t := by
  have a : (Y ⊗ₖ (1 : Matrix c c ℂ)) * (Y ⊗ₖ (1 : Matrix c c ℂ))ᴴ = (Y * Yᴴ) ⊗ₖ 1 := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  have b : (Y ⊗ₖ (1 : Matrix c c ℂ))ᴴ * (Y ⊗ₖ (1 : Matrix c c ℂ)) = (Yᴴ * Y) ⊗ₖ 1 := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  rw [gain,gain,a,b,trace_ptr,trace_ptr,trace_ptr]

theorem trace_all (r : Matrix (n × c) (n × c) ℂ) : trace (ptr r) = trace r := by
  simp [trace,ptr,Fintype.sum_prod_type]

/-- The cross term `tr r log (q + t r)` in the two eigenbases. -/
def track (U W : Matrix n n ℂ) (p q : n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, over U W i j * (p i * Real.log (q j + t * p i))

theorem track_deriv (U W : Matrix n n ℂ) {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 < q j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (track U W p q) (best U W p q t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have pos : q j + t * p i ≠ 0 := (add_pos_of_pos_of_nonneg (hq j) (mul_nonneg ht (hp i))).ne'
  have h := (((hasDerivAt_id t).mul_const (p i)).const_add (q j)).log pos
  refine ((h.const_mul (p i)).const_mul (over U W i j)).congr_deriv ?_
  change over U W i j * (p i * (1 * p i / (q j + t * p i))) = _
  ring

theorem track_limit {U W : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hW : W * Wᴴ = 1)
    {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    Tendsto (fun t => track U W p q t - (∑ i, p i) * Real.log t) atTop
      (𝓝 (∑ i, p i * Real.log (p i))) := by
  have tot (a : n → ℝ) : ∑ i, a i = ∑ i, ∑ j, over U W i j * a i :=
    sum_congr rfl fun i _ => by rw [← sum_mul,over_row hU hW,one_mul]
  have eq (t : ℝ) : track U W p q t - (∑ i, p i) * Real.log t =
      ∑ i, ∑ j, over U W i j * (p i * Real.log (q j + t * p i) - p i * Real.log t) := by
    rw [tot p,track,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [eq]
  rw [tot fun i => p i * Real.log (p i)]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
  rcases (hp i).eq_or_lt with h|h
  · simp [← h]
  have lim : Tendsto (fun t : ℝ => p i * Real.log (q j / t + p i)) atTop
      (𝓝 (p i * Real.log (p i))) := by
    apply Tendsto.const_mul
    have a : Tendsto (fun t : ℝ => q j / t + p i) atTop (𝓝 (p i)) := by
      simpa using (tendsto_const_nhds (x := q j)).div_atTop tendsto_id |>.add_const (p i)
    exact (Real.continuousAt_log h.ne').tendsto.comp a
  apply lim.congr'
  have big : ∀ᶠ t : ℝ in atTop, 0 < q j + t * p i := by
    have a : Tendsto (fun t : ℝ => q j + t * p i) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const h)
    exact a.eventually_gt_atTop 0
  filter_upwards [eventually_gt_atTop 0,big] with t ht hb
  rw [← mul_sub,← Real.log_div hb.ne' ht.ne']
  congr 2
  field_simp

variable {U W : Matrix (n × c) (n × c) ℂ} {u w : Matrix n n ℂ}
  {p q : n × c → ℝ} {p' q' : n → ℝ}

theorem best_mono (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1) (hu : u * uᴴ = 1) (hw : w * wᴴ = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hp' : ∀ i, 0 ≤ p' i) (hq' : ∀ i, 0 < q' i)
    (state : ptr (turn U p) = turn u p') (weight : ptr (turn W q) = turn w q')
    {t : ℝ} (ht : 0 ≤ t) : best u w p' q' t ≤ best U W p q t := by
  obtain ⟨Y,hY⟩ := gain_best hu hw hp' hq' ht
  rw [← hY,← state,← weight,← gain_ptr]
  exact gain_le hU hW hp hq _ ht

theorem trace_turn (hu : u * uᴴ = 1) : trace (turn u p') = ((∑ i, p' i : ℝ) : ℂ) := by
  rw [turn,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.mul_one,
    trace_diagonal]
  push_cast
  rfl

/-- Monotonicity of relative entropy, with the second argument positive definite. -/
theorem relative (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1) (hu : u * uᴴ = 1) (hw : w * wᴴ = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hp' : ∀ i, 0 ≤ p' i) (hq' : ∀ i, 0 < q' i)
    (state : ptr (turn U p) = turn u p') (weight : ptr (turn W q) = turn w q') :
    (∑ i, p' i * Real.log (p' i)) - track u w p' q' 0 ≤
      (∑ i, p i * Real.log (p i)) - track U W p q 0 := by
  let D := fun t => track U W p q t - track u w p' q' t
  have der (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt D (best U W p q t - best u w p' q' t) t :=
    (track_deriv U W hp hq ht).sub (track_deriv u w hp' hq' ht)
  have mono : MonotoneOn D (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (der t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(der t (le_of_lt ht)).deriv,sub_nonneg]
      exact best_mono hU hW hu hw hp hq hp' hq' state weight (le_of_lt ht)
  have mass : ∑ i, p i = ∑ i, p' i := by
    have h := trace_all (turn U p)
    rw [state,trace_turn hu,trace_turn hU] at h
    exact_mod_cast h.symm
  have lim := (track_limit (q := q) (mul_eq_one_comm.mp hU) hW hp).sub
    (track_limit (q := q') (mul_eq_one_comm.mp hu) hw hp')
  have low : ∀ᶠ t : ℝ in atTop, D 0 ≤ (track U W p q t - (∑ i, p i) * Real.log t) -
      (track u w p' q' t - (∑ i, p' i) * Real.log t) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    rw [mass]
    simp only [D] at h ⊢
    linarith
  have h := ge_of_tendsto lim low
  simp only [D] at h
  linarith

theorem track_zero (u w : Matrix n n ℂ) (p' q' : n → ℝ) :
    track u w p' q' 0 = ∑ j, ((wᴴ * turn u p' * w) j j).re * Real.log (q' j) := by
  simp only [track,zero_mul,add_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← over_diag,sum_mul]
  exact sum_congr rfl fun i _ => by ring

end Recomb.Quantum
#print axioms Recomb.Quantum.trace_ptr
#print axioms Recomb.Quantum.gain_ptr
#print axioms Recomb.Quantum.track_deriv
#print axioms Recomb.Quantum.track_limit
#print axioms Recomb.Quantum.best_mono
#print axioms Recomb.Quantum.relative
#print axioms Recomb.Quantum.track_zero
