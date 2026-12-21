import Mixture
import Offspring

/-! Recombination on a finite space. K is the law of the random
partition index, f labels the parents, L and X give the input law.
The selector is not an output coordinate. -/
noncomputable section
open Finset
namespace Recomb
variable {I V J Ω Y : Type} [Fintype I] [Fintype V] [Fintype Ω] [Fintype J]
  [DecidableEq J] (K : Law I) (f : I → V → J) (L : Law Ω) (X : V → Ω → Y)

def out := ((L.copies J).joint K).H (hide (fun r => clone X (f r)))

variable [DecidableEq V]

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem clone_one (r : I) (i : V) (y : V → Y) :
    (L.copies J).atValue (clone X (f r)) {i} y = L.atValue X {i} y := by
  classical
  simpa [Law.atValue,mul_ite,clone] using
    L.copies_proj (f r i) (fun v => if y i = X i v then 1 else 0)

omit [Fintype V] [DecidableEq V] in
theorem marginal (i : V) : out K f L X {i} = L.H X {i} := by
  classical
  let A := fun r => clone X (f r)
  have inv : ∀ r s y, (L.copies J).atValue (A r) {i} y =
      (L.copies J).atValue (A s) {i} y :=
    fun r s y => (clone_one f L X r i y).trans (clone_one f L X s i y).symm
  unfold out Law.H
  rw [Law.split]
  calc
    _ = ∑ r, K.p r * ∑ u, L.p u * -Real.log (L.mass X {i} u) := by
      refine sum_congr rfl fun r _ => congrArg (K.p r * ·) ?_
      rw [← L.copies_proj (f r i) (fun v => -Real.log (L.mass X {i} v))]
      refine sum_congr rfl fun u _ => ?_
      rw [stable K _ A _ inv,← Law.at_observed,clone_one]
      have e : L.atValue X {i} (fun j => clone X (f r) j u) = L.mass X {i} (u (f r i)) := by
        rw [← L.at_observed]
        unfold Law.atValue
        refine sum_congr rfl fun v _ => ?_
        apply ite_congr
        · apply propext
          simp [clone]
        all_goals intros; rfl
      rw [e]
    _ = _ := by rw [← sum_mul,K.total,one_mul]

theorem contraction {q : ℝ} (control : Controls K f q) :
    total (out K f L X) ≤ q * total (L.H X) := by
  have gap : blockSum K f (L.H X) ≤ out K f L X univ := by
    have e := concavity K (L.copies J) (fun r => clone X (f r)) (univ : Finset V)
    simpa only [clone_entropy,blockSum,out] using e
  apply le_trans _ (control.bound (L.shannon X) (L.increase X))
  unfold total singles
  simp only [marginal]
  exact sub_le_sub le_rfl gap

end Recomb
#print axioms Recomb.clone_one
#print axioms Recomb.marginal
#print axioms Recomb.contraction
