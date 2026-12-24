import Strong
import CoreSplit

/-! Sites carry finite-dimensional systems of arbitrary dimensions, next to a
common system. Trace out the sites off a set. Strong subadditivity makes the
entropy given the common system submodular in the set. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Recomb.Quantum
variable {V : Type} [Fintype V] [DecidableEq V] {α : V → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Basis labels on a set of sites. -/
abbrev Part (α : V → Type) (S : Finset V) := ∀ i : {i // i ∈ S}, α i
abbrev Rest (α : V → Type) (S : Finset V) := ∀ i : {i // i ∉ S}, α i

def glue (S : Finset V) (x : Part α S) (z : Rest α S) : ∀ i, α i :=
  fun i => if h : i ∈ S then x ⟨i,h⟩ else z ⟨i,h⟩

/-- The joint matrix of the sites in `S` and the common system. -/
def red (r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ) (S : Finset V) :
    Matrix (Part α S × κ) (Part α S × κ) ℂ :=
  fun x y => ∑ z : Rest α S, r (glue S x.1 z,x.2) (glue S y.1 z,y.2)

/-- Entropy of the sites in `S` given the common system. -/
def given (r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ) (S : Finset V) : ℝ :=
  vN (red r S) - vN (red r ∅)

def cut {p q r : V → Prop} [DecidablePred p] (cover : ∀ i, r i ↔ p i ∨ q i)
    (apart : ∀ i, q i → ¬ p i) :
    ((∀ i : {i // p i}, α i) × (∀ i : {i // q i}, α i)) ≃ (∀ i : {i // r i}, α i) where
  toFun x i := if h : p i then x.1 ⟨i,h⟩ else x.2 ⟨i,((cover i).mp i.2).resolve_left h⟩
  invFun y := (fun i => y ⟨i,(cover i).mpr (Or.inl i.2)⟩,fun i => y ⟨i,(cover i).mpr (Or.inr i.2)⟩)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact dif_pos i.2
    · exact dif_neg (apart i i.2)
  right_inv y := by
    funext i
    by_cases h : p i
    · exact dif_pos h
    · exact dif_neg h

variable (S T : Finset V)

def mix (a : Part α (S \ T)) (b : Part α (S ∩ T)) (c : Part α (T \ S)) (z : Rest α (S ∪ T)) :
    ∀ i, α i := fun i =>
  if s : i ∈ S then if t : i ∈ T then b ⟨i,mem_inter.mpr ⟨s,t⟩⟩ else a ⟨i,mem_sdiff.mpr ⟨s,t⟩⟩
  else if t : i ∈ T then c ⟨i,mem_sdiff.mpr ⟨t,s⟩⟩ else z ⟨i,by simp [s,t]⟩

/-- The four blocks of sites with the common system next to the intersection. -/
def three (r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ) :
    Matrix ((Part α (S \ T) × (Part α (S ∩ T) × κ)) × Part α (T \ S))
      ((Part α (S \ T) × (Part α (S ∩ T) × κ)) × Part α (T \ S)) ℂ :=
  fun x y => ∑ z : Rest α (S ∪ T),
    r (mix S T x.1.1 x.1.2.1 x.2 z,x.1.2.2) (mix S T y.1.1 y.1.2.1 y.2 z,y.1.2.2)

def left : (Part α (S \ T) × Part α (S ∩ T)) ≃ Part α S :=
  cut (fun i => by simp only [mem_sdiff,mem_inter]; tauto) (fun i h => by simp_all)

def right : (Part α (S ∩ T) × Part α (T \ S)) ≃ Part α T :=
  cut (fun i => by simp only [mem_sdiff,mem_inter]; tauto) (fun i h => by simp_all)

def both : (Part α S × Part α (T \ S)) ≃ Part α (S ∪ T) :=
  cut (fun i => by simp only [mem_sdiff,mem_union]; tauto) (fun i h => by simp_all)

def offS : (Part α (T \ S) × Rest α (S ∪ T)) ≃ Rest α S :=
  cut (fun i => by simp only [mem_sdiff,mem_union]; tauto) (fun i h => by simp_all)

def offT : (Part α (S \ T) × Rest α (S ∪ T)) ≃ Rest α T :=
  cut (fun i => by simp only [mem_sdiff,mem_union]; tauto) (fun i h => by simp_all)

def offBoth : (Part α (T \ S) × Rest α T) ≃ Rest α (S ∩ T) :=
  cut (fun i => by simp only [mem_sdiff,mem_inter]; tauto) (fun i h => by simp_all)

theorem three_all (r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ) :
    vN (three S T r) = vN (red r (S ∪ T)) := by
  let e : ((Part α (S \ T) × (Part α (S ∩ T) × κ)) × Part α (T \ S)) ≃ Part α (S ∪ T) × κ :=
    { toFun := fun x => (both S T (left S T (x.1.1,x.1.2.1),x.2),x.1.2.2)
      invFun := fun y => ((((left S T).symm ((both S T).symm y.1).1).1,
        (((left S T).symm ((both S T).symm y.1).1).2,y.2)),((both S T).symm y.1).2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  rw [← vN_sub e]
  congr 1
  ext x y
  refine sum_congr rfl fun z _ => ?_
  have h (a : Part α (S \ T)) (b : Part α (S ∩ T)) (c : Part α (T \ S)) :
      glue (S ∪ T) (both S T (left S T (a,b),c)) z = mix S T a b c z := by
    funext i
    by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> simp [glue,both,left,cut,mix,s,t]
  change _ = r (glue (S ∪ T) (both S T (left S T (x.1.1,x.1.2.1),x.2)) z,x.1.2.2)
    (glue (S ∪ T) (both S T (left S T (y.1.1,y.1.2.1),y.2)) z,y.1.2.2)
  rw [h,h]

theorem three_left (r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ) :
    vN (ptr (three S T r)) = vN (red r S) := by
  let e : (Part α (S \ T) × (Part α (S ∩ T) × κ)) ≃ Part α S × κ :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (left S T) (Equiv.refl κ))
  rw [← vN_sub e]
  congr 1
  ext x y
  have h (a : Part α (S \ T)) (b : Part α (S ∩ T)) (c : Part α (T \ S)) (z : Rest α (S ∪ T)) :
      glue S (left S T (a,b)) (offS S T (c,z)) = mix S T a b c z := by
    funext i
    by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> simp [glue,offS,left,cut,mix,s,t]
  change ∑ c, ∑ z, _ = ∑ z, r (glue S (left S T (x.1,x.2.1)) z,x.2.2)
    (glue S (left S T (y.1,y.2.1)) z,y.2.2)
  rw [← (offS S T).sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun c _ => sum_congr rfl fun z _ => by rw [h,h]

theorem three_right (r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ) :
    vN (rear (three S T r)) = vN (red r T) := by
  let e : ((Part α (S ∩ T) × κ) × Part α (T \ S)) ≃ Part α T × κ :=
    { toFun := fun x => (right S T (x.1.1,x.2),x.1.2)
      invFun := fun y => ((((right S T).symm y.1).1,y.2),((right S T).symm y.1).2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  rw [← vN_sub e]
  congr 1
  ext x y
  have h (a : Part α (S \ T)) (b : Part α (S ∩ T)) (c : Part α (T \ S)) (z : Rest α (S ∪ T)) :
      glue T (right S T (b,c)) (offT S T (a,z)) = mix S T a b c z := by
    funext i
    by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> simp [glue,offT,right,cut,mix,s,t]
  change ∑ a, ∑ z, _ = ∑ z, r (glue T (right S T (x.1.1,x.2)) z,x.1.2)
    (glue T (right S T (y.1.1,y.2)) z,y.1.2)
  rw [← (offT S T).sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => by rw [h,h]; rfl

theorem three_meet (r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ) :
    ptr (rear (three S T r)) = red r (S ∩ T) := by
  ext x y
  have h (a : Part α (S \ T)) (b : Part α (S ∩ T)) (c : Part α (T \ S)) (z : Rest α (S ∪ T)) :
      glue (S ∩ T) b (offBoth S T (c,offT S T (a,z))) = mix S T a b c z := by
    funext i
    by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> simp [glue,offT,offBoth,cut,mix,s,t]
  change ∑ c, ∑ a, ∑ z, _ = ∑ z, r (glue (S ∩ T) x.1 z,x.2) (glue (S ∩ T) y.1 z,y.2)
  rw [← (offBoth S T).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [← (offT S T).sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun z _ => by rw [h,h]; rfl

theorem three_pos {r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ} (h : r.PosSemidef) :
    (three S T r).PosSemidef := by
  have e : three S T r = ∑ z : Rest α (S ∪ T),
      r.submatrix (fun x => (mix S T x.1.1 x.1.2.1 x.2 z,x.1.2.2))
        (fun x => (mix S T x.1.1 x.1.2.1 x.2 z,x.1.2.2)) := by
    ext x y
    simp [three,Matrix.sum_apply]
  rw [e]
  exact posSemidef_sum _ fun z _ => h.submatrix _

/-- Conditional quantum entropy is normalized and submodular. -/
theorem quantum_sub [∀ i, Nonempty (α i)]
    {r : Matrix ((∀ i, α i) × κ) ((∀ i, α i) × κ) ℂ} (h : r.PosSemidef) : Submod (given r) := by
  refine ⟨sub_self _,fun S T => ?_⟩
  have s := strong (three_pos S T h)
  rw [three_all,three_meet,three_left,three_right] at s
  unfold given
  linarith

end Recomb.Quantum
#print axioms Recomb.Quantum.three_all
#print axioms Recomb.Quantum.three_left
#print axioms Recomb.Quantum.three_right
#print axioms Recomb.Quantum.three_meet
#print axioms Recomb.Quantum.three_pos
#print axioms Recomb.Quantum.quantum_sub
