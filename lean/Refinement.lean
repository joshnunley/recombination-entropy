import Collision
import Cylinder

/-! Give each first parent an independent partition to trace back
through. Distinct branches have distinct ordered parent labels. -/
noncomputable section
open Finset
namespace Recomb
variable {I J V U W : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype U] [Fintype W]
  [DecidableEq J] [DecidableEq V] [DecidableEq W] (K : Law I) (f : I → V → J)
  (L : Law U) (g : U → V → W)

def traceBack (z : I × (J → U)) (i : V) := (f z.1 i, g (z.2 (f z.1 i)) i)

omit [Fintype I] [Fintype J] [Fintype U] [Fintype W] in
theorem meet_part (z : I × (J → U)) (j : J) (w : W) :
    part (traceBack f g z) (j,w) = part (f z.1) j ∩ part (g (z.2 j)) w := by
  ext i
  by_cases h : f z.1 i = j <;> simp [part,traceBack,h]

theorem kernel_compose (p : Finset V → ℝ) :
    kernel ((L.copies J).joint K) (traceBack f g) p =
      kernel K f (kernel L g p) := by
  funext S
  unfold kernel
  rw [Law.split]
  refine sum_congr rfl fun r _ => congrArg (K.p r * ·) ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fintype.prod_prod_type,meet_part,← inter_assoc,prod_mul_distrib,Law.copies]

omit [Fintype I] [Fintype U] in
theorem trace_same (z : I × (J → U)) {A : Finset V} {i : V} (hi : i ∈ A) :
    together (traceBack f g z) A =
      together (f z.1) A * together (g (z.2 (f z.1 i))) A := by
  rw [withSite _ hi,withSite _ hi,withSite _ hi]
  have e : (∀ k ∈ A, traceBack f g z k = traceBack f g z i) ↔
      (∀ k ∈ A, f z.1 k = f z.1 i) ∧
      (∀ k ∈ A, g (z.2 (f z.1 i)) k = g (z.2 (f z.1 i)) i) := by
    simp only [traceBack,Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨fun k hk => (h k hk).1,fun k hk => ?_⟩
      simpa only [(h k hk).1] using (h k hk).2
    rintro ⟨h,h'⟩ k hk
    simp only [h k hk,h' k hk,and_self]
  simp only [e,ite_and,ite_mul,one_mul,zero_mul]

theorem chance_compose {A : Finset V} (h : A.Nonempty) :
    chance ((L.copies J).joint K) (traceBack f g) A = chance K f A * chance L g A := by
  obtain ⟨i,hi⟩ := h
  unfold chance
  rw [Law.split,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_assoc]
  congr 1
  simp only [trace_same f g _ hi,mul_left_comm _ (together (f r) A),← mul_sum]
  exact congrArg (together (f r) A * ·) (L.copies_proj (f r i) (fun u => together (g u) A))

end Recomb
#print axioms Recomb.meet_part
#print axioms Recomb.kernel_compose
#print axioms Recomb.trace_same
#print axioms Recomb.chance_compose
