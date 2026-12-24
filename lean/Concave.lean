import Strong

/-! Concavity of von Neumann entropy, by comparing diagonals in one eigenbasis,
and the comparison with the logarithm of a second matrix. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Recomb.Quantum
variable {n : Type} [Fintype n] [DecidableEq n]

theorem over_col {U W : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hW : Wᴴ * W = 1) (j : n) :
    ∑ i, over U W i j = 1 := by
  have h : ((Wᴴ * U) * (Wᴴ * U)ᴴ) j j = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc U,
      hU,Matrix.one_mul,hW,one_apply_eq]
  rw [Matrix.mul_apply] at h
  have h' := congrArg Complex.re h
  rw [Complex.re_sum] at h'
  rw [← Complex.one_re,← h']
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  rfl

theorem vN_turn {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (p : n → ℝ) :
    vN (turn U p) = ∑ i, Real.negMulLog (p i) := by
  have h : (turn U p).charpoly = (diagonal fun i => (p i : ℂ)).charpoly := by
    rw [turn,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp hU,Matrix.one_mul]
  rw [← vN_diagonal,vN,vN,h]

theorem turn_pos (U : Matrix n n ℂ) {p : n → ℝ} (hp : ∀ i, 0 ≤ p i) : (turn U p).PosSemidef :=
  (PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hp i)).mul_mul_conjTranspose_same U

theorem diag_nonneg {U W : Matrix n n ℂ} {p : n → ℝ} (hp : ∀ i, 0 ≤ p i) (j : n) :
    0 ≤ ((Wᴴ * turn U p * W) j j).re := by
  rw [← over_diag]
  exact sum_nonneg fun i _ => mul_nonneg (over_nonneg _ _ _ _) (hp i)

/-- Taking the diagonal in another basis does not decrease the entropy. -/
theorem pinch {U W : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1) {p : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    ∑ i, Real.negMulLog (p i) ≤ ∑ j, Real.negMulLog ((Wᴴ * turn U p * W) j j).re := by
  have a (j : n) : ∑ i, over U W i j * Real.negMulLog (p i) ≤
      Real.negMulLog ((Wᴴ * turn U p * W) j j).re := by
    rw [← over_diag]
    exact Real.concaveOn_negMulLog.le_map_sum (fun i _ => over_nonneg _ _ _ _)
      (over_col hU (mul_eq_one_comm.mp hW) j) fun i _ => hp i
  refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => a j)
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,over_row (mul_eq_one_comm.mp hU) hW,one_mul]

theorem vN_spectral {M : Matrix n n ℂ} (h : M.PosSemidef) :
    ∃ (U : Matrix n n ℂ) (p : n → ℝ), U * Uᴴ = 1 ∧ (∀ i, 0 ≤ p i) ∧ M = turn U p ∧
      vN M = ∑ i, Real.negMulLog (p i) := by
  obtain ⟨U,p,hU,hp,e,_⟩ := spectral h
  exact ⟨U,p,hU,hp,e,by rw [e,vN_turn hU]⟩

theorem mix_pos {T : Type} [Fintype T] {w : T → ℝ} (hw : ∀ a, 0 ≤ w a) {r : T → Matrix n n ℂ}
    (hr : ∀ a, (r a).PosSemidef) : (∑ a, (w a : ℂ) • r a).PosSemidef :=
  posSemidef_sum _ fun a _ => (hr a).smul (Complex.zero_le_real.mpr (hw a))

/-- Von Neumann entropy is concave. -/
theorem vN_concave {T : Type} [Fintype T] {w : T → ℝ} (hw : ∀ a, 0 ≤ w a) (one : ∑ a, w a = 1)
    {r : T → Matrix n n ℂ} (hr : ∀ a, (r a).PosSemidef) :
    ∑ a, w a * vN (r a) ≤ vN (∑ a, (w a : ℂ) • r a) := by
  obtain ⟨W,q,hW,hq,eq,vq⟩ := vN_spectral (mix_pos hw hr)
  choose U p hU hp ep vp using fun a => vN_spectral (hr a)
  have d (j : n) : q j = ∑ a, w a * ((Wᴴ * r a * W) j j).re := by
    have h := turn_inner hW q
    rw [← eq] at h
    have k := congrArg Complex.re (congrFun (congrFun h j) j)
    rw [diagonal_apply_eq,Complex.ofReal_re,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,
      Complex.re_sum] at k
    rw [← k]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  have c (j : n) : ∑ a, w a * Real.negMulLog ((Wᴴ * r a * W) j j).re ≤ Real.negMulLog (q j) := by
    rw [d]
    refine Real.concaveOn_negMulLog.le_map_sum (fun a _ => hw a) one fun a _ => ?_
    rw [Set.mem_Ici,ep a]
    exact diag_nonneg (hp a) j
  rw [vq]
  refine le_trans ?_ (sum_le_sum fun j _ => c j)
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum,vp a]
  refine mul_le_mul_of_nonneg_left ?_ (hw a)
  have h := pinch (hU a) hW (hp a)
  rwa [← ep a] at h

/-- Klein's inequality for matrices of equal trace, in the eigenbasis of the
second one. -/
theorem klein {U W : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1) {p q : n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j) (mass : ∑ i, p i = ∑ j, q j) :
    ∑ i, Real.negMulLog (p i) ≤
      -∑ j, ((Wᴴ * turn U p * W) j j).re * Real.log (q j) := by
  have scalar (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.negMulLog a ≤ -(a * Real.log b) + b - a := by
    rcases ha.eq_or_lt with rfl | pos
    · simp [hb.le]
    have l := Real.log_le_sub_one_of_pos (div_pos hb pos)
    rw [Real.log_div hb.ne' pos.ne'] at l
    have m := mul_le_mul_of_nonneg_left l ha
    have e : a * (b / a - 1) = b - a := by field_simp
    rw [e] at m
    rw [Real.negMulLog]
    linarith
  have row (f : n → ℝ) : ∑ i, f i = ∑ i, ∑ j, over U W i j * f i :=
    sum_congr rfl fun i _ => by rw [← sum_mul,over_row (mul_eq_one_comm.mp hU) hW,one_mul]
  have col (f : n → ℝ) : ∑ j, f j = ∑ i, ∑ j, over U W i j * f j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by
      rw [← sum_mul,over_col hU (mul_eq_one_comm.mp hW),one_mul]
  have t : ∑ j, ((Wᴴ * turn U p * W) j j).re * Real.log (q j) =
      ∑ i, ∑ j, over U W i j * (p i * Real.log (q j)) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← over_diag,sum_mul]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  have main : ∑ i, Real.negMulLog (p i) ≤
      ∑ i, ∑ j, over U W i j * (-(p i * Real.log (q j)) + q j - p i) := by
    rw [row]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (scalar _ _ (hp i) (hq j)) (over_nonneg _ _ _ _)
  refine main.trans (le_of_eq ?_)
  simp only [mul_sub,mul_add,mul_neg,sum_sub_distrib,sum_add_distrib,sum_neg_distrib]
  rw [← col,← row,t,mass]
  ring

end Recomb.Quantum
#print axioms Recomb.Quantum.vN_turn
#print axioms Recomb.Quantum.pinch
#print axioms Recomb.Quantum.vN_concave
#print axioms Recomb.Quantum.klein
