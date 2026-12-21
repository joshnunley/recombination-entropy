import Copies
import Surplus

/-! Given the partition, atoms factor by independent parents. -/
noncomputable section
open Finset
namespace Recomb
variable {V J Ω Y : Type} [Fintype V] [Fintype Ω] [Fintype J]
  [DecidableEq J] (L : Law Ω) (X : V → Ω → Y) (f : V → J)

def clone (i : V) (x : J → Ω) := X i (x (f i))

theorem partitioned (x : J → Ω) :
    (L.copies J).mass (clone X f) univ x =
      ∏ j, L.mass X (part f j) (x j) := by
  classical
  let W := fun j => Law.cell X (part f j) (x j)
  have e (v : J → Ω) :
      v ∈ Law.cell (clone X f) univ x ↔ ∀ j, v j ∈ W j := by
    simp only [W,Law.obs,part,mem_filter,mem_univ,true_and,clone]
    constructor
    · intro eq j i hi
      rw [← hi]; exact eq i trivial
    · exact fun eq i _ => eq _ i rfl
  let g (j : J) (u : Ω) := if u ∈ W j then L.p u else 0
  have p (j : J) : L.mass X (part f j) (x j) = ∑ u, g j u := by
    unfold g; rw [← sum_filter,filter_mem_eq_inter,univ_inter]; rfl
  simp only [p,Fintype.prod_sum]
  unfold Law.mass
  rw [← sum_subset (subset_univ (Law.cell (clone X f) univ x)) (f := fun v => ∏ j, g j (v j)) ?_]
  · exact sum_congr rfl fun v hv => prod_congr rfl fun j _ => by simp [g,(e v).mp hv j]
  intro v _ h
  rw [e] at h
  obtain ⟨j,hj⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ j) (by simp [g,hj])

theorem clone_entropy :
    (L.copies J).H (clone X f) univ = ∑ j, L.H X (part f j) := by
  unfold Law.H
  simp only [partitioned, Real.log_prod (fun j _ => (L.positive X (part f j) _).ne'),
    ← sum_neg_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => L.copies_proj j (fun u => -Real.log (L.mass X (part f j) u))

end Recomb
#print axioms Recomb.partitioned
#print axioms Recomb.clone_entropy
