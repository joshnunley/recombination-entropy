import Likelihood

/-! The selector is sampled independently, then concealed. -/
noncomputable section
open Finset
namespace Recomb
variable {I Ω V Y : Type} [Fintype I] [Fintype Ω] (w : Law I) (L : Law Ω)
  (A : I → V → Ω → Y)

def hide (i : V) (x : I × Ω) := A x.1 i x.2

theorem mixture (S : Finset V) (y : V → Y) :
    (L.joint w).atValue (hide A) S y = ∑ r, w.p r * L.atValue (A r) S y := by
  classical
  simp [Law.atValue,Law.joint,hide,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
  apply ite_congr <;> intros <;> rfl

theorem dominated (S : Finset V) (r : I) (u : Ω) :
    w.p r * L.mass (A r) S u ≤ (L.joint w).mass (hide A) S (r,u) := by
  classical
  rw [← (L.joint w).at_observed,mixture]
  change _ ≤ ∑ a, w.p a * L.atValue (A a) S (fun i => A r i u)
  rw [← L.at_observed]
  refine single_le_sum (f := fun a => w.p a * L.atValue (A a) S (fun i => A r i u)) ?_ (mem_univ r)
  intro a _
  apply mul_nonneg (w.pos _).le
  apply sum_nonneg
  intro v _
  split
  · exact (L.pos _).le
  exact le_rfl

theorem concavity (S : Finset V) :
    (∑ r, w.p r * L.H (A r) S) ≤ (L.joint w).H (hide A) S := by
  rw [Law.H, Law.split]
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (w.pos r).le
  exact L.cross_entropy (A r) (L.joint w) (hide A) S
    (fun u => (L.joint w).mass (hide A) S (r,u))
    (fun u => ((L.joint w).at_observed (hide A) S (r,u)).symm)
    (fun _ => Law.positive ..)

theorem stable (S : Finset V) (invar : ∀ r t y, L.atValue (A r) S y = L.atValue (A t) S y)
    (r : I) (u : Ω) : (L.joint w).mass (hide A) S (r,u) = L.mass (A r) S u := by
  rw [← Law.at_observed,mixture]
  calc
    _ = ∑ t, w.p t * L.mass (A r) S u := by
      refine sum_congr rfl fun t _ => ?_
      rw [invar t r]
      exact congrArg (w.p t * ·) (L.at_observed (A r) S u)
    _ = _ := by rw [← sum_mul,w.total,one_mul]

end Recomb
#print axioms Recomb.dominated
#print axioms Recomb.concavity
#print axioms Recomb.stable
