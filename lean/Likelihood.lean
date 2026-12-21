import Copies
import Shannon

/-! Compare any observation with a second one, possibly on a different
sample space. Only the realized atoms of the first law are charged. -/
noncomputable section
open Finset
namespace Recomb.Law
variable {Ω Z V Y : Type} [Fintype Ω] [Fintype Z]
  (L : Law Ω) (X : V → Ω → Y) (M : Law Z) (Y' : V → Z → Y)

open scoped Classical in
def atValue (S : Finset V) (y : V → Y) :=
  ∑ u, if ∀ i ∈ S, y i = X i u then L.p u else 0

theorem at_observed (S : Finset V) (u : Ω) :
    L.atValue X S (fun i => X i u) = L.mass X S u := by
  classical
  unfold atValue mass cell
  rw [sum_filter]

open scoped Classical in
omit [Fintype Z] in
theorem one_atom (S : Finset V) (z : Z) :
    ∑ u, (if ∀ i ∈ S, X i u = Y' i z then L.p u / L.mass X S u else 0) ≤ 1 := by
  classical
  by_cases h : ∃ v, ∀ i ∈ S, X i v = Y' i z
  · obtain ⟨v,hv⟩ := h
    have e (u : Ω) : (∀ i ∈ S, X i u = Y' i z) ↔ u ∈ cell X S v := by
      rw [obs]
      exact ⟨fun a i hi => (hv i hi).trans (a i hi).symm,fun a i hi => (a i hi).symm.trans (hv i hi)⟩
    simp only [e,← sum_filter,filter_mem_eq_inter,univ_inter,L.normalize]
    exact le_rfl
  simp [not_exists.mp h]

theorem cross (S : Finset V) (Zval : Ω → ℝ)
    (eq : ∀ u, Zval u = M.atValue Y' S (fun i => X i u)) :
    ∑ u, L.p u * (Zval u / L.mass X S u) ≤ 1 := by
  classical
  calc
    _ = ∑ u, ∑ z, M.p z * (if ∀ i ∈ S, X i u = Y' i z then L.p u / L.mass X S u else 0) := by
      refine sum_congr rfl fun u _ => ?_
      rw [eq,atValue,div_eq_mul_inv,sum_mul,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      split <;> ring
    _ ≤ 1 := by
      rw [sum_comm]
      refine le_trans ?_ M.total.le
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (M.pos z).le (L.one_atom X Y' S z)

theorem cross_entropy (S : Finset V) (Zval : Ω → ℝ)
    (eq : ∀ u, Zval u = M.atValue Y' S (fun i => X i u)) (pos : ∀ u, 0 < Zval u) :
    L.H X S ≤ ∑ u, L.p u * (-Real.log (Zval u)) := by
  have aux (u : Ω) := Real.log_le_sub_one_of_pos (div_pos (pos u) (L.positive X S u))
  have step : ∑ u, (L.p u * -Real.log (L.mass X S u) - L.p u * -Real.log (Zval u)) ≤
      ∑ u, (L.p u * (Zval u / L.mass X S u) - L.p u) := by
    refine sum_le_sum fun u _ => ?_
    have a := aux u
    rw [Real.log_div (pos u).ne' (L.positive X S u).ne'] at a
    linarith [mul_le_mul_of_nonneg_left a (L.pos u).le]
  rw [sum_sub_distrib,sum_sub_distrib,L.total] at step
  exact sub_nonpos.mp (step.trans (sub_nonpos.mpr (L.cross X M Y' S Zval eq)))

end Recomb.Law
#print axioms Recomb.Law.cross
#print axioms Recomb.Law.cross_entropy
