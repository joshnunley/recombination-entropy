import Tensor
import Cylinder

/-! Recombination of sparse joint mass functions with one fixed
partition. Parent labels may be unused. -/
noncomputable section
open Finset
namespace Recomb
variable {V Y J : Type} [Fintype V] [Fintype Y] [Fintype J] [DecidableEq V] [DecidableEq J]

open scoped Classical in
def cyl (p : (V → Y) → ℝ) (S : Finset V) (y : V → Y) :=
  ∑ v, if ∀ i ∈ S, y i = v i then p v else 0

theorem cyl_empty {p : (V → Y) → ℝ} (hp : Prob p) (y : V → Y) : cyl p ∅ y = 1 := by
  simp [cyl,hp.sum]

theorem cyl_full (p : (V → Y) → ℝ) (y : V → Y) : cyl p univ y = p y := by
  classical
  have e (x : V → Y) : (∀ i ∈ univ, y i = x i) ↔ y = x := by simp [funext_iff]
  simp only [cyl,e]; simp

def gather (f : V → J) (v : J → V → Y) (i : V) := v (f i) i
def blockLaw (f : V → J) (p : (V → Y) → ℝ) := reassemble (gather f) p

theorem prob_block (f : V → J) {p : (V → Y) → ℝ} (hp : Prob p) : Prob (blockLaw f p) :=
  prob_reassemble _ hp

theorem cyl_block (f : V → J) (p : (V → Y) → ℝ) (S : Finset V) (y : V → Y) :
    cyl (blockLaw f p) S y = ∏ j, cyl p (S ∩ part f j) y := by
  classical
  have scatter (P : Prop) [Decidable P] (w : (J → V → Y) → ℝ) :
      (if P then ∑ x, w x else 0) = ∑ x, if P then w x else 0 := by
    by_cases h : P <;> simp [h]
  simp only [cyl,blockLaw,reassemble,push,scatter]
  rw [sum_comm,Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (gather f x)]
  · simp only [if_true]
    have e : (∀ i ∈ S, y i = gather f x i) ↔
        ∀ j, ∀ i ∈ S ∩ part f j, y i = x j i := by
      simp only [part,mem_inter,mem_filter,mem_univ,true_and,gather]
      constructor
      · rintro h _ i ⟨hi,rfl⟩; exact h i hi
      · exact fun h i hi => h _ i ⟨hi,rfl⟩
    by_cases h : ∀ i ∈ S, y i = gather f x i
    · rw [if_pos h]
      exact prod_congr rfl fun j _ => (if_pos ((e.mp h) j)).symm
    rw [if_neg h]
    obtain ⟨j,hj⟩ := not_forall.mp (mt e.mpr h)
    exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm
  · intro z _ hz; simp [Ne.symm hz]
  · simp

theorem block_composition (f : V → J) (g : V → J) (p : (V → Y) → ℝ) :
    blockLaw f (blockLaw g p) = blockLaw (fun i => (f i,g i)) p := by
  funext y
  rw [← cyl_full (blockLaw f (blockLaw g p)) y,← cyl_full (blockLaw (fun i => (f i,g i)) p)]
  have e (j k : J) : part (fun i => (f i,g i)) (j,k) = part f j ∩ part g k := by
    ext i; simp [part]
  simp only [cyl_block,Fintype.prod_prod_type,e,univ_inter]

end Recomb
#print axioms Recomb.cyl_empty
#print axioms Recomb.cyl_full
#print axioms Recomb.prob_block
#print axioms Recomb.cyl_block
#print axioms Recomb.block_composition
