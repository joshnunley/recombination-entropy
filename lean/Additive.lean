import Traces
import Concave

/-! Von Neumann entropy adds over the blocks of a product. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Recomb.Quantum
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (Y i)]

theorem neg_prod {T : Type} [DecidableEq T] (s : Finset T) (a : T → ℝ) :
    Real.negMulLog (∏ i ∈ s, a i) =
      ∑ i ∈ s, ∏ j ∈ s, if j = i then Real.negMulLog (a j) else a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [prod_insert hi,Real.negMulLog_mul,ih,sum_insert hi,prod_insert hi,if_pos rfl,mul_sum]
      have e : ∏ j ∈ s, (if j = i then Real.negMulLog (a j) else a j) = ∏ j ∈ s, a j :=
        prod_congr rfl fun j hj => if_neg fun h : j = i => hi (h ▸ hj)
      rw [e,mul_comm]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [prod_insert hi,if_neg fun h : i = k => hi (h ▸ hk)]

/-- A product over blocks is diagonal in the product basis. -/
theorem split_spectral {r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (h : r.PosSemidef)
    (one : trace r = 1) (P : Partition V) :
    (splitState P r).PosSemidef ∧ vN (splitState P r) = ∑ B ∈ P.parts, vN (reduced r B) := by
  choose U p hU hp e v using fun B : P.parts => vN_spectral (reduced_pos h B.1)
  let T : Matrix (∀ i, Y i) (∀ i, Y i) ℂ := fun x k => ∏ B, U B (fun i => x i) (fun i => k i)
  let q (k : ∀ i, Y i) : ℝ := ∏ B, p B (fun i => k i)
  have hT : T * Tᴴ = 1 := by
    ext x y
    rw [Matrix.mul_apply]
    have s (k : ∀ i, Y i) : T x k * Tᴴ k y =
        ∏ B, (U B (fun i => x i) (fun i => k i) * (U B)ᴴ (fun i => k i) (fun i => y i)) := by
      rw [conjTranspose_apply,prod_mul_distrib]
      simp only [T,star_prod,conjTranspose_apply]
    simp only [s]
    rw [sum_blocks P fun B a => U B (fun i => x i) a * (U B)ᴴ a fun i => y i]
    simp only [← Matrix.mul_apply,hU]
    by_cases xy : x = y
    · subst y
      simp
    · rw [one_apply_ne xy]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp xy
      refine prod_eq_zero (mem_univ ⟨P.part i,P.part_mem.mpr (mem_univ i)⟩) (one_apply_ne ?_)
      exact fun g => hi (congrFun g ⟨i,P.mem_part (mem_univ i)⟩)
  have eT : splitState P r = turn T q := by
    ext x y
    rw [turn,Matrix.mul_apply]
    have s (k : ∀ i, Y i) : (T * diagonal fun i => (q i : ℂ)) x k * Tᴴ k y =
        ∏ B, ((U B * diagonal fun i => (p B i : ℂ)) (fun i => x i) (fun i => k i) *
          (U B)ᴴ (fun i => k i) (fun i => y i)) := by
      have c : ((q k : ℝ) : ℂ) = ∏ B, (p B (fun i => k i) : ℂ) := Complex.ofReal_prod _ _
      rw [mul_diagonal,conjTranspose_apply,c,prod_mul_distrib]
      simp only [mul_diagonal,conjTranspose_apply,prod_mul_distrib,T,star_prod]
    simp only [s]
    rw [sum_blocks P fun B a =>
      (U B * diagonal fun i => (p B i : ℂ)) (fun i => x i) a * (U B)ᴴ a fun i => y i]
    simp only [← Matrix.mul_apply]
    unfold splitState
    rw [← prod_coe_sort]
    refine prod_congr rfl fun B _ => ?_
    rw [e B]
    rfl
  have mass (B : P.parts) : ∑ a, p B a = 1 := by
    have t := trace_turn (p' := p B) (hU B)
    rw [← e B,trace_reduced,one] at t
    exact_mod_cast t.symm
  refine ⟨eT ▸ turn_pos T fun k => prod_nonneg fun B _ => hp B _,?_⟩
  rw [eT,vN_turn hT,← sum_coe_sort P.parts fun B => vN (reduced r B)]
  simp only [q,neg_prod]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_blocks P fun C a => if C = B then Real.negMulLog (p C a) else p C a,v B]
  rw [prod_eq_single_of_mem B (mem_univ B)]
  · simp
  · intro C _ ne
    simp only [if_neg ne]
    exact mass C

end Recomb.Quantum
#print axioms Recomb.Quantum.neg_prod
#print axioms Recomb.Quantum.split_spectral
