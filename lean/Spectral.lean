import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Von Neumann entropy of a finite matrix, and the concave variational
problem behind the monotonicity of relative entropy. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix
namespace Recomb.Quantum
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Sum of `-x log x` over the eigenvalues, with multiplicity. -/
def vN (M : Matrix n n ℂ) : ℝ := (M.charpoly.roots.map fun z => Real.negMulLog z.re).sum

theorem vN_eigen {M : Matrix n n ℂ} (h : M.IsHermitian) :
    vN M = ∑ i, Real.negMulLog (h.eigenvalues i) := by
  rw [vN,h.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  rfl

theorem vN_sub (e : m ≃ n) (M : Matrix n n ℂ) : vN (M.submatrix e e) = vN M := by
  have h := Matrix.charpoly_reindex e.symm M
  rw [reindex_apply,Equiv.symm_symm] at h
  rw [vN,vN,h]

theorem vN_diagonal (p : n → ℝ) :
    vN (diagonal fun i => (p i : ℂ)) = ∑ i, Real.negMulLog (p i) := by
  rw [vN,charpoly_diagonal,Polynomial.roots_prod _ _
    (prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map]
  rfl

/-- Value of a trial matrix `Y` against a pair of matrices. -/
def gain (r s Y : Matrix n n ℂ) (t : ℝ) : ℝ :=
  2 * (trace (r * Y)).re - (trace (s * (Y * Yᴴ))).re - t * (trace (r * (Yᴴ * Y))).re

def turn (U : Matrix n n ℂ) (p : n → ℝ) := U * diagonal (fun i => (p i : ℂ)) * Uᴴ

/-- Squared overlaps of the two bases. -/
def over (U W : Matrix n n ℂ) (i j : n) : ℝ := Complex.normSq ((Wᴴ * U) j i)

theorem over_nonneg (U W : Matrix n n ℂ) (i j : n) : 0 ≤ over U W i j := Complex.normSq_nonneg _

theorem over_row {U W : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hW : W * Wᴴ = 1) (i : n) :
    ∑ j, over U W i j = 1 := by
  have h : ((Wᴴ * U)ᴴ * (Wᴴ * U)) i i = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc W,
      hW,Matrix.one_mul,hU,one_apply_eq]
  rw [Matrix.mul_apply] at h
  have h' := congrArg Complex.re h
  rw [Complex.re_sum] at h'
  rw [← Complex.one_re,← h']
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  rfl

theorem over_diag (U W : Matrix n n ℂ) (p : n → ℝ) (j : n) :
    ∑ i, over U W i j * p i = ((Wᴴ * turn U p * W) j j).re := by
  have h : Wᴴ * turn U p * W = (Wᴴ * U) * diagonal (fun i => (p i : ℂ)) * (Wᴴ * U)ᴴ := by
    simp only [turn,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [h,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

theorem term_le {a y : ℂ} {p s : ℝ} (hs : 0 < s) :
    2 * (p * (starRingEnd ℂ a * y).re) - s * Complex.normSq y ≤ Complex.normSq a * (p^2 / s) := by
  rw [mul_div_assoc',le_div_iff₀ hs]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg (p * a.re - s * y.re),sq_nonneg (p * a.im - s * y.im)]

theorem term_eq {a : ℂ} {p s : ℝ} (hs : 0 < s) :
    2 * (p * (starRingEnd ℂ a * (((p/s : ℝ) : ℂ) * a)).re) -
      s * Complex.normSq (((p/s : ℝ) : ℂ) * a) = Complex.normSq a * (p^2 / s) := by
  rw [mul_left_comm (starRingEnd ℂ a),← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.normSq_mul,Complex.normSq_ofReal]
  field_simp
  ring

/-- The trial value in the two eigenbases. -/
theorem gain_split {U W : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1)
    (p q : n → ℝ) (Y : Matrix n n ℂ) (t : ℝ) :
    gain (turn U p) (turn W q) Y t = ∑ i, ∑ j,
      (2 * (p i * (starRingEnd ℂ ((Wᴴ * U) j i) * (Wᴴ * Y * U) j i).re) -
        (q j + t * p i) * Complex.normSq ((Wᴴ * Y * U) j i)) := by
  let M := Wᴴ * U
  let N := Wᴴ * Y * U
  have a : trace (turn U p * Y) = ∑ i, ∑ j, (p i : ℂ) * (starRingEnd ℂ (M j i) * N j i) := by
    have e : trace (turn U p * Y) = trace (diagonal (fun i => (p i : ℂ)) * (Mᴴ * N)) := by
      have e' : Mᴴ * N = Uᴴ * (Y * U) := by
        simp only [M,N,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc W,hW,Matrix.one_mul]
      rw [e',turn,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e,trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,diagonal_mul,Matrix.mul_apply,mul_sum]
    rfl
  have b : trace (turn W q * (Y * Yᴴ)) = ∑ i, ∑ j, (q j : ℂ) * (Complex.normSq (N j i) : ℂ) := by
    have e : trace (turn W q * (Y * Yᴴ)) = trace (diagonal (fun i => (q i : ℂ)) * (N * Nᴴ)) := by
      have e' : N * Nᴴ = Wᴴ * (Y * (Yᴴ * W)) := by
        simp only [N,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U,hU,Matrix.one_mul]
      rw [e',turn,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e,trace,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,diagonal_mul,Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj]
  have c : trace (turn U p * (Yᴴ * Y)) = ∑ i, ∑ j, (p i : ℂ) * (Complex.normSq (N j i) : ℂ) := by
    have e : trace (turn U p * (Yᴴ * Y)) = trace (diagonal (fun i => (p i : ℂ)) * (Nᴴ * N)) := by
      have e' : Nᴴ * N = Uᴴ * (Yᴴ * (Y * U)) := by
        simp only [N,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc W,hW,Matrix.one_mul]
      rw [e',turn,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e,trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,diagonal_mul,Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
  rw [gain,a,b,c]
  simp only [Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re,Complex.re_ofReal_mul,mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def best (U W : Matrix n n ℂ) (p q : n → ℝ) (t : ℝ) :=
  ∑ i, ∑ j, over U W i j * (p i ^ 2 / (q j + t * p i))

theorem gain_le {U W : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1)
    {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j) (Y : Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) : gain (turn U p) (turn W q) Y t ≤ best U W p q t := by
  rw [gain_split hU hW]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    term_le (add_pos_of_pos_of_nonneg (hq j) (mul_nonneg ht (hp i)))

theorem gain_best {U W : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hW : W * Wᴴ = 1)
    {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Y, gain (turn U p) (turn W q) Y t = best U W p q t := by
  let N : Matrix n n ℂ := fun j i => ((p i / (q j + t * p i) : ℝ) : ℂ) * (Wᴴ * U) j i
  refine ⟨W * N * Uᴴ,?_⟩
  have e : Wᴴ * (W * N * Uᴴ) * U = N := by
    have hU' := mul_eq_one_comm.mp hU
    have hW' := mul_eq_one_comm.mp hW
    calc
      _ = (Wᴴ * W) * N * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [hU',hW',Matrix.one_mul,Matrix.mul_one]
  rw [gain_split hU hW,e]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    term_eq (add_pos_of_pos_of_nonneg (hq j) (mul_nonneg ht (hp i)))

end Recomb.Quantum
#print axioms Recomb.Quantum.vN_eigen
#print axioms Recomb.Quantum.vN_sub
#print axioms Recomb.Quantum.vN_diagonal
#print axioms Recomb.Quantum.over_row
#print axioms Recomb.Quantum.over_diag
#print axioms Recomb.Quantum.gain_split
#print axioms Recomb.Quantum.gain_le
#print axioms Recomb.Quantum.gain_best
