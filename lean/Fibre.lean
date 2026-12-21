import CoreSplit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Shannon entropy of simultaneous observations on a finite probability
space. Use the positive support as sample space. No zero logarithms occur. -/
noncomputable section
open Finset
namespace Recomb
variable {Ω V Y : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ u, 0 < p u
  total : ∑ u, p u = 1

namespace Law
variable (L : Law Ω) (X : V → Ω → Y)

open scoped Classical in
def cell (S : Finset V) (u : Ω) : Finset Ω :=
  univ.filter fun v => ∀ i ∈ S, X i u = X i v

theorem obs {S : Finset V} {u v : Ω} :
    v ∈ cell X S u ↔ ∀ i ∈ S, X i u = X i v := by simp [cell]

theorem self (S : Finset V) (u : Ω) : u ∈ cell X S u :=
  (obs X).mpr fun _ _ => rfl

theorem flip {S : Finset V} {u v : Ω} : v ∈ cell X S u ↔ u ∈ cell X S v := by
  rw [obs,obs]
  exact ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩

theorem nest {S T : Finset V} {u : Ω} (st : T ⊆ S) : cell X S u ⊆ cell X T u :=
  fun _ h => (obs X).mpr fun i hi => (obs X).mp h i (st hi)

theorem same {S : Finset V} {u v : Ω} (h : v ∈ cell X S u) : cell X S u = cell X S v := by
  ext w
  rw [obs,obs]
  have h' := (obs X).mp h
  exact ⟨fun h i hi => (h' i hi).symm.trans (h _ hi), fun h i hi => (h' i hi).trans (h _ hi)⟩

def mass (S : Finset V) (u : Ω) := ∑ v ∈ cell X S u, L.p v

def H (S : Finset V) := ∑ u, L.p u * (- Real.log (L.mass X S u))

theorem positive (S : Finset V) (u : Ω) : 0 < L.mass X S u :=
  sum_pos (fun v _ => L.pos v) ⟨u,self X _ _⟩

theorem across {S : Finset V} {u v : Ω} (h : v ∈ cell X S u) :
    L.mass X S u = L.mass X S v := by rw [mass,mass,same X h]

theorem normalize (S : Finset V) (u : Ω) :
    ∑ v ∈ cell X S u, L.p v / L.mass X S v = 1 := by
  calc
    _ = ∑ v ∈ cell X S u, L.p v * (L.mass X S u)⁻¹ :=
      sum_congr rfl fun v hv => by rw [div_eq_mul_inv,L.across X hv]
    _ = 1 := by rw [← sum_mul]; exact mul_inv_cancel₀ (L.positive X S u).ne'

variable [DecidableEq V] [DecidableEq Ω]

theorem rectangle {S T : Finset V} {u v w : Ω} (hs : w ∈ cell X S u) (ht : w ∈ cell X T v) :
    cell X S u ∩ cell X T v = cell X (S ∪ T) w ∧ v ∈ cell X (S ∩ T) u := by
  constructor
  · rw [same X hs, same X ht]
    ext t
    simp only [mem_inter,obs,mem_union]
    grind
  · exact (obs X).mpr fun i hi => ((obs X).mp hs i (mem_inter.mp hi).1).trans
      (((obs X).mp ht i (mem_inter.mp hi).2).symm)

end Law
end Recomb
#print axioms Recomb.Law.obs
#print axioms Recomb.Law.nest
#print axioms Recomb.Law.same
#print axioms Recomb.Law.normalize
#print axioms Recomb.Law.rectangle
