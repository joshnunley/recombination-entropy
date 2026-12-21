import Patterns

/-! Identify the sparse joint arrays with observations on the
positive sample space used by the one-step theorem. -/
noncomputable section
open Finset Real
namespace Recomb

variable {Ω I V Y : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype Y]
  [Fintype I] (K : Law I) (f : I → V → V) (L : Law Ω) (X : V → Ω → Y)

def array := push (fun u i => X i u) L.p
def entropy (p : (V → Y) → ℝ) (S : Finset V) :=
  ∑ y, p y * -log (cyl p S y)

theorem array_prob : Prob (array L X) :=
  prob_push ⟨fun i => (L.pos i).le,L.total⟩ _

theorem eval_array (g : (V → Y) → ℝ) :
    (∑ y, array L X y * g y) = ∑ u, L.p u * g (fun i => X i u) := by
  classical
  simp only [array,push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]; simp

theorem array_cyl (T : Finset V) (y : V → Y) :
    cyl (array L X) T y = L.atValue X T y := by
  classical
  have a := eval_array L X (fun v => if ∀ i ∈ T, y i = v i then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at a
  unfold cyl Law.atValue
  refine a.trans (sum_congr rfl fun u _ => ?_)
  split_ifs <;> rfl

theorem array_ent : entropy (array L X) = L.H X := by
  funext S
  unfold entropy
  rw [eval_array]
  simp only [array_cyl,Law.at_observed,Law.H]

theorem array_clone (a : V → V) :
    array (L.copies V) (clone X a) = blockLaw a (array L X) := by
  funext y
  rw [← cyl_full (array (L.copies V) _) y,← cyl_full (blockLaw a _) y]
  simp only [array_cyl,cyl_block,univ_inter,clone_atom]

end Recomb
#print axioms Recomb.array_prob
#print axioms Recomb.eval_array
#print axioms Recomb.array_cyl
#print axioms Recomb.array_ent
#print axioms Recomb.array_clone
