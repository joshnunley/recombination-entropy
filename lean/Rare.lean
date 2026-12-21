import Flag
import Contraction

/-! Repeating a single Boolean observation exactly realizes each
support's entropy function, up to the bit's own entropy. -/
noncomputable section
open Finset
namespace Recomb
variable {V J I : Type} [Fintype V] [Fintype I] [Fintype J]
  [DecidableEq V] [DecidableEq J]

def coin (u : ℝ) (lo : 0 < u) (hi : u < 1) : Law Bool where
  p b := if b then u else 1-u
  pos b := by cases b <;> simp [lo,hi]
  total := by simp

def repeatOn (S : Finset V) (i : V) (b : Bool) := if i ∈ S then b else false

variable (L : Law Bool) (S : Finset V)

omit [Fintype V] in
theorem coin_entropy (T : Finset V) :
    L.H (repeatOn S) T = uncertainty L * hit S T := by
  classical
  by_cases e : (S ∩ T).Nonempty
  · obtain ⟨i,hi⟩ := e
    have a (u : Bool) : Law.cell (repeatOn S) T u = {u} := by
      ext v
      rw [Law.obs,mem_singleton]
      constructor
      · exact fun eq => by simpa [repeatOn,(mem_inter.mp hi).1] using
          (eq i (mem_inter.mp hi).2).symm
      rintro rfl; simp
    have ex : (S ∩ T).Nonempty := ⟨i,hi⟩
    simp [Law.H,Law.mass,a,hit,ex,uncertainty]
  have a (u : Bool) : Law.cell (repeatOn S) T u = univ := by
    ext v
    simp only [Law.obs,mem_univ,iff_true]
    intro i hi
    have n : i ∉ S := fun h => e ⟨i,mem_inter.mpr ⟨h,hi⟩⟩
    simp [repeatOn,n]
  simp only [Law.H,Law.mass,a,L.total,hit,if_neg e,Real.log_one,neg_zero,mul_zero,sum_const_zero]

theorem amount : singles (L.H (repeatOn S)) = S.card * uncertainty L := by
  unfold singles
  simp only [coin_entropy,← mul_sum]
  rw [show ∑ i, hit S {i} = S.card from hit_sum S,mul_comm]

theorem starting (hs : S.Nonempty) :
    total (L.H (repeatOn S)) = (S.card - 1 : ℝ) * uncertainty L := by
  rw [total,amount,coin_entropy]
  simp [hit,hs,sub_mul]

theorem descendants (K : Law I) (f : I → V → J) :
    blockSum K f (L.H (repeatOn S)) = expect K f S * uncertainty L := by
  unfold blockSum expect
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  simp only [coin_entropy,← mul_sum,hits]
  ring

end Recomb
#print axioms Recomb.coin_entropy
#print axioms Recomb.starting
#print axioms Recomb.descendants
