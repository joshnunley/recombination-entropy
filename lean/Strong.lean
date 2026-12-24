import Relative

/-! Strong subadditivity of von Neumann entropy for three finite systems.
Compare a state with the identity on `a` times its marginal on `b` and `c`.
A positive multiple of the identity handles singular marginals. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix Filter Topology
open scoped Kronecker ComplexOrder
namespace Recomb.Quantum
variable {n a b c y : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype y] [DecidableEq y]

theorem spectral {M : Matrix n n ℂ} (h : M.PosSemidef) :
    ∃ (U : Matrix n n ℂ) (p : n → ℝ), U * Uᴴ = 1 ∧ (∀ i, 0 ≤ p i) ∧ M = turn U p ∧
      vN M = - ∑ i, p i * Real.log (p i) := by
  refine ⟨h.1.eigenvectorUnitary,h.1.eigenvalues,?_,h.eigenvalues_nonneg,?_,?_⟩
  · exact Unitary.coe_mul_star_self _
  · have e := h.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at e
    exact e
  · rw [vN_eigen h.1,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [Real.negMulLog,neg_mul]

theorem turn_inner {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (p : n → ℝ) :
    Uᴴ * turn U p * U = diagonal fun i => (p i : ℂ) := by
  have h := mul_eq_one_comm.mp hU
  calc
    _ = (Uᴴ * U) * diagonal (fun i => (p i : ℂ)) * (Uᴴ * U) := by
      simp only [turn,Matrix.mul_assoc]
    _ = _ := by rw [h,Matrix.one_mul,Matrix.mul_one]

theorem turn_shift {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (p : n → ℝ) (e : ℝ) :
    turn U (fun i => p i + e) = turn U p + (e : ℂ) • 1 := by
  have h : diagonal (fun i => ((p i + e : ℝ) : ℂ)) =
      diagonal (fun i => (p i : ℂ)) + (e : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases ij : i = j
    · subst j; simp
    · simp [ij]
  rw [turn,h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hU]
  rfl

/-- Partial trace over the first factor. -/
def front (s : Matrix (a × y) (a × y) ℂ) : Matrix y y ℂ := fun i j => ∑ x, s (x,i) (x,j)

theorem ptr_pos {r : Matrix (y × c) (y × c) ℂ} (h : r.PosSemidef) : (ptr r).PosSemidef := by
  have e : ptr r = ∑ x, r.submatrix (fun i => (i,x)) (fun i => (i,x)) := by
    ext i j
    simp [ptr,Matrix.sum_apply]
  rw [e]
  exact posSemidef_sum _ fun x _ => h.submatrix _

theorem front_pos {s : Matrix (a × y) (a × y) ℂ} (h : s.PosSemidef) : (front s).PosSemidef := by
  have e : front s = ∑ x, s.submatrix (fun i => (x,i)) (fun i => (x,i)) := by
    ext i j
    simp [front,Matrix.sum_apply]
  rw [e]
  exact posSemidef_sum _ fun x _ => h.submatrix _

theorem wide_unit {V : Matrix y y ℂ} (h : V * Vᴴ = 1) :
    ((1 : Matrix a a ℂ) ⊗ₖ V) * ((1 : Matrix a a ℂ) ⊗ₖ V)ᴴ = 1 := by
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h,Matrix.one_mul,
    one_kronecker_one]

theorem wide_turn (V : Matrix y y ℂ) (q : y → ℝ) :
    turn ((1 : Matrix a a ℂ) ⊗ₖ V) (fun x => q x.2) = 1 ⊗ₖ turn V q := by
  have e : diagonal (fun x : a × y => (q x.2 : ℂ)) =
      (1 : Matrix a a ℂ) ⊗ₖ diagonal (fun i => (q i : ℂ)) := by
    rw [← diagonal_one,diagonal_kronecker_diagonal]
    simp
  rw [turn,e,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.one_mul]
  rfl

theorem wide_diag (s : Matrix (a × y) (a × y) ℂ) (V : Matrix y y ℂ) (f : y → ℝ) :
    ∑ x : a × y, ((((1 : Matrix a a ℂ) ⊗ₖ V)ᴴ * s * ((1 : Matrix a a ℂ) ⊗ₖ V)) x x).re * f x.2 =
      ∑ j, ((Vᴴ * front s * V) j j).re * f j := by
  have e (i : a) (j : y) :
      (((1 : Matrix a a ℂ) ⊗ₖ V)ᴴ * s * ((1 : Matrix a a ℂ) ⊗ₖ V)) (i,j) (i,j) =
        (Vᴴ * s.submatrix (fun k => (i,k)) (fun k => (i,k)) * V) j j := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,kroneckerMap_apply,
      one_apply,submatrix_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
      apply_ite star,star_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true]
  have t (j : y) : (Vᴴ * front s * V) j j =
      ∑ i, (Vᴴ * s.submatrix (fun k => (i,k)) (fun k => (i,k)) * V) j j := by
    have h : front s = ∑ x, s.submatrix (fun i => (x,i)) (fun i => (x,i)) := by
      ext i j
      simp [front,Matrix.sum_apply]
    rw [h,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [t,Complex.re_sum,sum_mul]
  exact sum_congr rfl fun i _ => by rw [e]

theorem soft (q : y → ℝ) (k : ℝ) :
    Tendsto (fun e : ℝ => ∑ j, q j * Real.log (q j + e * k)) (𝓝[>] 0)
      (𝓝 (∑ j, q j * Real.log (q j))) := by
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases h : q j = 0
  · simp [h]
  apply Tendsto.const_mul
  have a : Tendsto (fun e : ℝ => q j + e * k) (𝓝[>] 0) (𝓝 (q j)) := by
    have c : Continuous fun e : ℝ => q j + e * k := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (Real.continuousAt_log h).tendsto.comp a

abbrev shape (a b c : Type) := Equiv.prodAssoc a b c

/-- The first system discarded from three. -/
def rear (r : Matrix ((a × b) × c) ((a × b) × c) ℂ) : Matrix (b × c) (b × c) ℂ :=
  front (r.submatrix (shape a b c).symm (shape a b c).symm)

theorem strong [Nonempty c] {r : Matrix ((a × b) × c) ((a × b) × c) ℂ} (hr : r.PosSemidef) :
    vN r + vN (ptr (rear r)) ≤ vN (ptr r) + vN (rear r) := by
  let g := shape a b c
  have hback := front_pos (hr.submatrix g.symm)
  obtain ⟨U,p,hU,hp,er,vr⟩ := spectral hr
  obtain ⟨u,p',hu,hp',er',vr'⟩ := spectral (ptr_pos hr)
  obtain ⟨V,q,hV,hq,eb,vb⟩ := spectral (M := rear r) hback
  obtain ⟨v,q',hv,hq',eb',vb'⟩ := spectral (ptr_pos (r := rear r) hback)
  let k : ℝ := Fintype.card c
  have hk : 0 < k := by unfold k; exact_mod_cast Fintype.card_pos
  let W := ((1 : Matrix a a ℂ) ⊗ₖ V).submatrix g g
  have hW : W * Wᴴ = 1 := by
    unfold W
    rw [conjTranspose_submatrix,submatrix_mul_equiv,wide_unit hV,submatrix_one_equiv]
  have wt (f : b × c → ℝ) : turn W (fun x => f (g x).2) =
      ((1 : Matrix a a ℂ) ⊗ₖ turn V f).submatrix g g := by
    have d : diagonal (fun x => (f (g x).2 : ℂ)) =
        (diagonal (fun x : a × (b × c) => (f x.2 : ℂ))).submatrix g g := by
      rw [submatrix_diagonal_equiv]
      rfl
    rw [← wide_turn,turn,turn,d,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  have flat : ptr (rear r) = front (ptr r) := by
    ext i j
    exact sum_comm
  have small (e : ℝ) (he : 0 < e) :
      (∑ i, p' i * Real.log (p' i)) - ∑ j, q' j * Real.log (q' j + e * k) ≤
        (∑ i, p i * Real.log (p i)) - ∑ j, q j * Real.log (q j + e * 1) := by
    have weight : ptr (turn W (fun x => q (g x).2 + e)) =
        turn ((1 : Matrix a a ℂ) ⊗ₖ v) (fun x => q' x.2 + e * k) := by
      rw [wt fun j => q j + e,wide_turn v fun j => q' j + e * k,turn_shift hV,turn_shift hv,
        ← eb,← eb']
      ext ⟨i,j⟩ ⟨i',j'⟩
      by_cases ii : i = i'
      · subst i'
        by_cases jj : j = j'
        · subst j'
          simp [ptr,sum_add_distrib,g,k,mul_comm]
        · simp [ptr,g,jj]
      · simp [ptr,g,ii]
    have h := relative hU hW hu (wide_unit hv) hp
      (fun x => add_pos_of_nonneg_of_pos (hq (g x).2) he) hp'
      (fun x => add_pos_of_nonneg_of_pos (hq' x.2) (mul_pos he hk)) (er ▸ er') weight
    rw [track_zero,track_zero,← er,← er',wide_diag _ v fun j => Real.log (q' j + e * k),← flat,
      eb',turn_inner hv] at h
    have big : ∑ x, ((Wᴴ * r * W) x x).re * Real.log (q (g x).2 + e) =
        ∑ j, q j * Real.log (q j + e * 1) := by
      have mid : Wᴴ * r * W = (((1 : Matrix a a ℂ) ⊗ₖ V)ᴴ * r.submatrix g.symm g.symm *
          ((1 : Matrix a a ℂ) ⊗ₖ V)).submatrix g g := by
        have rr : r = (r.submatrix g.symm g.symm).submatrix g g := by simp
        conv_lhs => rw [rr]
        unfold W
        rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
      rw [mid]
      simp only [submatrix_apply]
      rw [g.sum_comp fun x => ((((1 : Matrix a a ℂ) ⊗ₖ V)ᴴ * r.submatrix g.symm g.symm *
        ((1 : Matrix a a ℂ) ⊗ₖ V)) x x).re * Real.log (q x.2 + e),
        wide_diag _ V fun j => Real.log (q j + e)]
      change ∑ j, ((Vᴴ * rear r * V) j j).re * _ = _
      rw [eb,turn_inner hV]
      simp
    rw [big] at h
    simpa using h
  have lim₁ := (soft q' k).const_sub (∑ i, p' i * Real.log (p' i))
  have lim₂ := (soft q 1).const_sub (∑ i, p i * Real.log (p i))
  have h := le_of_tendsto_of_tendsto lim₁ lim₂
    (eventually_nhdsWithin_of_forall fun e he => small e he)
  rw [vr,vr',vb,vb']
  linarith

end Recomb.Quantum
#print axioms Recomb.Quantum.spectral
#print axioms Recomb.Quantum.turn_shift
#print axioms Recomb.Quantum.ptr_pos
#print axioms Recomb.Quantum.wide_diag
#print axioms Recomb.Quantum.soft
#print axioms Recomb.Quantum.strong
