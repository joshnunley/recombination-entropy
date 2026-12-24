import StateTime
import Production
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! The initial loss rate for density matrices. Klein's inequality bounds the
entropy increment on both sides, and continuity of the matrix logarithm makes
the bounds meet. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix Filter Topology
open scoped ComplexOrder
namespace Recomb.Quantum

section logarithm
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix logarithm of the functional calculus. -/
def matLog (s : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log s

theorem log_spectral {s : Matrix n n ℂ} (h : s.PosDef) :
    ∃ (W : Matrix n n ℂ) (q : n → ℝ), W * Wᴴ = 1 ∧ (∀ i, 0 < q i) ∧ s = turn W q ∧
      matLog s = turn W fun i => Real.log (q i) := by
  refine ⟨h.1.eigenvectorUnitary,h.1.eigenvalues,Unitary.coe_mul_star_self _,h.eigenvalues_pos,
    ?_,?_⟩
  · have e := h.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at e
    exact e
  · rw [matLog,h.1.cfc_eq,IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl

theorem trace_log {W : Matrix n n ℂ} {q : n → ℝ} (r : Matrix n n ℂ) :
    (trace (r * turn W q)).re = ∑ j, ((Wᴴ * r * W) j j).re * q j := by
  have e : trace (r * turn W q) = trace ((Wᴴ * r * W) * diagonal fun i => (q i : ℂ)) := by
    rw [turn,← Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e,trace,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply,mul_diagonal,mul_comm,Complex.re_ofReal_mul,mul_comm]

/-- Klein's inequality, with equality for equal matrices. -/
theorem vN_log {r s : Matrix n n ℂ} (hr : r.PosSemidef) (hs : s.PosDef) (mass : trace r = trace s) :
    vN r ≤ -(trace (r * matLog s)).re ∧ vN s = -(trace (s * matLog s)).re := by
  obtain ⟨W,q,hW,hq,es,el⟩ := log_spectral hs
  obtain ⟨U,p,hU,hp,er,vr⟩ := vN_spectral hr
  rw [el,trace_log,trace_log]
  constructor
  · rw [vr,er]
    refine klein hU hW hp hq ?_
    rw [er,es,trace_turn hU,trace_turn hW] at mass
    exact_mod_cast mass
  · rw [es,turn_inner hW,vN_turn hW,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [diagonal_apply_eq,Complex.ofReal_re,Real.negMulLog,neg_mul]

open scoped Matrix.Norms.L2Operator in
theorem log_continuous : ContinuousOn (matLog (n := n)) {s | s.PosDef} := by
  have h : ContinuousOn (matLog (n := n)) {s | IsSelfAdjoint s ∧ IsUnit s} := CFC.continuousOn_log
  exact h.mono fun s hs => ⟨hs.1,hs.isUnit⟩

attribute [local irreducible] matLog

theorem trace_tendsto {T : Type} {l : Filter T} {a b : T → Matrix n n ℂ} {A B : Matrix n n ℂ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    Tendsto (fun t => -(trace (a t * b t)).re) l (𝓝 (-(trace (A * B)).re)) := by
  have e (A B : Matrix n n ℂ) : -(trace (A * B)).re = -(∑ x, ∑ y, A x y * B y x).re := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  simp only [e]
  have entry {c : T → Matrix n n ℂ} {C : Matrix n n ℂ} (hc : Tendsto c l (𝓝 C)) (x y : n) :
      Tendsto (fun t => c t x y) l (𝓝 (C x y)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc x) y
  have s : Tendsto (fun t => ∑ x, ∑ y, a t x y * b t y x) l (𝓝 (∑ x, ∑ y, A x y * B y x)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      (entry ha x y).mul (entry hb y x)
  exact ((Complex.continuous_re.tendsto _).comp s).neg

/-- Positive definiteness persists nearby among positive semidefinite matrices. -/
theorem near_posDef {T : Type} {l : Filter T} {r : T → Matrix n n ℂ} {s : Matrix n n ℂ}
    (hs : s.PosDef) (lim : Tendsto r l (𝓝 s)) (hr : ∀ᶠ t in l, (r t).PosSemidef) :
    ∀ᶠ t in l, (r t).PosDef := by
  have d : Tendsto (fun t => (r t).det) l (𝓝 s.det) :=
    (continuous_id.matrix_det.tendsto s).comp lim
  have ne := d.eventually_ne hs.det_pos.ne'
  filter_upwards [hr,ne] with t ht hd
  exact ht.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))

/-- The right derivative of von Neumann entropy at a positive definite state. -/
theorem vN_deriv {r : ℝ → Matrix n n ℂ} {d : Matrix n n ℂ} (hr : ∀ t, 0 ≤ t → (r t).PosSemidef)
    (mass : ∀ t, 0 ≤ t → trace (r t) = 1) (pos : (r 0).PosDef)
    (der : ∀ x y, HasDerivWithinAt (fun t => r t x y) (d x y) (Set.Ici 0) 0) :
    HasDerivWithinAt (fun t => vN (r t)) (-(trace (d * matLog (r 0))).re) (Set.Ici 0) 0 := by
  have slope : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (r t - r 0)) (𝓝[>] 0) (𝓝 d) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
    have h := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).mp
      ((der x y).mono Set.Ioi_subset_Ici_self)
    refine h.congr fun t => ?_
    rw [slope_def_module,sub_zero,Complex.real_smul]
    rfl
  have lim : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
    exact ((der x y).continuousWithinAt.mono Set.Ioi_subset_Ici_self).tendsto
  have semi : ∀ᶠ t in 𝓝[>] (0 : ℝ), (r t).PosSemidef :=
    eventually_nhdsWithin_of_forall fun t ht => hr t (le_of_lt ht)
  have near := near_posDef pos lim semi
  have logs : Tendsto (fun t => matLog (r t)) (𝓝[>] 0) (𝓝 (matLog (r 0))) :=
    (log_continuous (r 0) pos).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,near⟩)
  have value (L : ℝ → Matrix n n ℂ) (hL : Tendsto L (𝓝[>] 0) (𝓝 (matLog (r 0)))) :
      Tendsto (fun t : ℝ => -(trace ((((t⁻¹ : ℝ) : ℂ) • (r t - r 0)) * L t)).re) (𝓝[>] 0)
        (𝓝 (-(trace (d * matLog (r 0))).re)) := trace_tendsto slope hL
  have form (t : ℝ) (L : Matrix n n ℂ) : -(trace ((((t⁻¹ : ℝ) : ℂ) • (r t - r 0)) * L)).re =
      t⁻¹ * (-(trace (r t * L)).re - -(trace (r 0 * L)).re) := by
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,Matrix.sub_mul,trace_sub,
      Complex.sub_re]
    ring
  have key : HasDerivWithinAt (fun t => vN (r t)) (-(trace (d * matLog (r 0))).re) (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (value _ logs) (value _ tendsto_const_nhds) ?_ ?_
    · filter_upwards [near,self_mem_nhdsWithin] with t ht tp
      have tp : 0 < t := tp
      have k := vN_log (hr 0 le_rfl) ht ((mass 0 le_rfl).trans (mass t tp.le).symm)
      rw [form,slope_def_module,sub_zero,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [k.1,k.2]) (inv_nonneg.mpr tp.le)
    · filter_upwards [self_mem_nhdsWithin] with t tp
      have tp : 0 < t := tp
      have k := vN_log (hr t tp.le) pos ((mass t tp.le).trans (mass 0 le_rfl).symm)
      rw [form,slope_def_module,sub_zero,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [k.1,k.2]) (inv_nonneg.mpr tp.le)
  exact hasDerivWithinAt_Ioi_iff_Ici.mp key

end logarithm

variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (Y i)] {w : Partition V → ℝ} [Nonempty V]

/-- Entropy production of a positive definite state. -/
def stateProduction (w : Partition V → ℝ) (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) : ℝ :=
  (trace ((r - recombState w r) * matLog r)).re

/-- It is the initial loss rate of the total correlation. -/
theorem state_loss (hw : Prob w) {r : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (h : StateSolves w r)
    (pos : (r 0).PosDef) :
    HasDerivWithinAt (fun t => totalCorrelation (r t)) (-stateProduction w (r 0)) (Set.Ici 0) 0 := by
  have st (t : ℝ) (ht : 0 ≤ t) := state_prob hw h ht
  have move (x y : ∀ i, Y i) : HasDerivWithinAt (fun t => r t x y)
      ((recombState w (r 0) - r 0) x y) (Set.Ici 0) 0 := h.equation 0 le_rfl x y
  have d := vN_deriv (fun t ht => (st t ht).pos) (fun t ht => (st t ht).unit) pos move
  have v : -(trace ((recombState w (r 0) - r 0) * matLog (r 0))).re = stateProduction w (r 0) := by
    rw [stateProduction,← neg_sub (recombState w (r 0)) (r 0),Matrix.neg_mul,trace_neg,Complex.neg_re]
  rw [v] at d
  have site (t : ℝ) (ht : 0 ≤ t) (i : V) : reduced (r t) {i} = reduced (r 0) {i} := by
    have e := state_rep hw h ht
    rw [e]
    exact recomb_reduced (prob_flow hw ht) h.start i
  have c (t : ℝ) (ht : 0 ≤ t) : totalCorrelation (r t) =
      ∑ i, vN (reduced (r 0) {i}) - vN (r t) := by
    unfold totalCorrelation
    simp only [site t ht]
  exact (d.const_sub (∑ i, vN (reduced (r 0) {i}))).congr (fun t ht => c t ht) (c 0 le_rfl)

/-- The instantaneous bound, from the exponential bound. -/
theorem stateProduction_ge (hV : 2 ≤ Fintype.card V) (hw : Prob w)
    {r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (h : State r) (pos : r.PosDef) :
    (1 - coef w univ) * totalCorrelation r ≤ stateProduction w r := by
  let ρ (t : ℝ) := recombState (flow w t) r
  have z : ρ 0 = r := state_zero w r
  have sol : StateSolves w ρ := state_flow hw h
  have d := state_loss hw sol (by rwa [z])
  rw [z] at d
  let a := 1 - coef w univ
  let T := totalCorrelation r
  have T0 : 0 ≤ T := by
    have s := static_comparison (w := w) hw (entropy_sub h)
    have b := (entropy_sub h)
    have u : vN r ≤ ∑ i, vN (reduced r {i}) := by
      have g (S : Finset V) : entropyOn r S ≤ ∑ i ∈ S, entropyOn r {i} := by
        induction S using Finset.induction_on with
        | empty => rw [b.empty,sum_empty]
        | insert i S hi ih =>
            have k := b.pair {i} S
            rw [singleton_inter_of_notMem hi,b.empty,← insert_eq] at k
            rw [sum_insert hi]
            linarith
      have k := g univ
      rwa [entropy_full] at k
    exact sub_nonneg.mpr u
  have e : HasDerivWithinAt (fun t => Real.exp (-(a * t)) * T - totalCorrelation (ρ t))
      (-a * T + stateProduction w r) (Set.Ici 0) 0 := by
    have x : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (-a) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul a).neg).exp
      refine this.congr_deriv ?_
      simp
    exact ((x.mul_const T).hasDerivWithinAt.sub d).congr_deriv (by ring)
  have nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.exp (-(a * t)) * T - totalCorrelation (ρ t) := by
    have c := state_contract (prob_flow hw ht) h
    rw [coef_flow hw ht] at c
    have b := mul_le_mul_of_nonneg_right (flow_decay hV hw ht) T0
    exact sub_nonneg.mpr (c.trans b)
  have low : 0 ≤ -a * T + stateProduction w r := by
    have s := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).mp
      (e.mono Set.Ioi_subset_Ici_self)
    refine ge_of_tendsto s (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have tp : 0 < t := ht
    rw [slope_def_field,z]
    have : Real.exp (-(a * 0)) * T - totalCorrelation r = 0 := by simp [T]
    rw [this,sub_zero,sub_zero]
    exact div_nonneg (nn t tp.le) tp.le
  linarith

/-- On diagonal states it is the classical production. -/
theorem stateProduction_law (hw : Prob w) {p : (∀ i, Y i) → ℝ} (hp : Prob p) (pos : ∀ y, 0 < p y) :
    stateProduction w (lawState p) = production w p := by
  have q := solution_production hw (flow_solves hw hp)
    (fun y => by simpa only [flow_zero w hp] using pos y) le_rfl
  have s := state_loss hw (state_flow hw (state_law hp))
    (by rw [state_zero w (lawState p)]; exact law_posDef pos)
  simp only [flow_zero w hp] at q
  rw [state_zero w (lawState p)] at s
  have e (t : ℝ) (ht : 0 ≤ t) : totalCorrelation (recombState (flow w t) (lawState p)) =
      TC (recomb (flow w t) p) := by
    rw [recomb_law,total_law (prob_recomb (prob_flow hw ht) hp)]
  have s' := s.congr (fun t ht => (e t ht).symm) (e 0 le_rfl).symm
  have u := (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ q s'
  linarith

/-- The last equality in (10) for positive definite states. -/
theorem state_infimum [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) :
    IsGLB {q | ∃ r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ, r.PosDef ∧ State r ∧ 0 < totalCorrelation r ∧
      stateProduction w r / totalCorrelation r = q} (1 - coef w univ) := by
  constructor
  · rintro _ ⟨r,pos,h,tc,rfl⟩
    exact (le_div_iff₀ tc).mpr (stateProduction_ge hV hw h pos)
  · intro b hb
    refine (production_infimum (Y := Y) hV hw).2 ?_
    rintro _ ⟨p,pos,hp,tc,rfl⟩
    have k := hb ⟨lawState p,law_posDef pos,state_law hp,by rwa [total_law hp],rfl⟩
    rwa [stateProduction_law hw hp pos,total_law hp] at k

end Recomb.Quantum
#print axioms Recomb.Quantum.vN_log
#print axioms Recomb.Quantum.vN_deriv
#print axioms Recomb.Quantum.state_loss
#print axioms Recomb.Quantum.stateProduction_ge
#print axioms Recomb.Quantum.stateProduction_law
#print axioms Recomb.Quantum.state_infimum
