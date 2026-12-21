import Refinement

/-! Construct the partition at any generation. Its update on every
cylinder is iteration, and its probability of one parent is a power. -/
noncomputable section
open Finset
namespace Recomb

structure Plan (V : Type) where
  I : Type
  J : Type
  fi : Fintype I
  fj : Fintype J
  dj : DecidableEq J
  K : @Law I fi
  f : I → V → J

namespace Plan
attribute [local instance] fi fj dj
variable {V : Type} (a b : Plan V)

def root (V : Type) : Plan V where
  I := Unit
  J := Unit
  fi := inferInstance
  fj := inferInstance
  dj := inferInstance
  K := ⟨fun _ => 1,fun _ => one_pos,by simp⟩
  f _ _ := ()

def next : Plan V where
  I := a.I × (a.J → b.I)
  J := a.J × b.J
  fi := inferInstance
  fj := inferInstance
  dj := inferInstance
  K := (b.K.copies a.J).joint a.K
  f := traceBack a.f b.f

def history : ℕ → Plan V
  | 0 => root V
  | n + 1 => a.next (history n)

variable [Fintype V] [DecidableEq V]

def update := kernel a.K a.f
def collisionProb := chance a.K a.f
def Bound (q : ℝ) := Universal a.K a.f q

theorem trace_kernel (n : ℕ) (p : Finset V → ℝ) :
    (a.history n).update p = a.update^[n] p := by
  induction n with
  | zero =>
    funext S
    change (∑ _ : Unit, (1:ℝ) * ∏ j : Unit, p (S ∩ part (fun _ => ()) j)) = p S
    simp [part]
  | succ n ih =>
    rw [history,Function.iterate_succ_apply',← ih]
    exact kernel_compose _ _ _ _ _

theorem trace_chance (n : ℕ) {A : Finset V} (h : A.Nonempty) :
    (a.history n).collisionProb A = a.collisionProb A ^ n := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := h
    rw [pow_zero]
    change (∑ _ : Unit, (1:ℝ) * together (fun _ => ()) A) = 1
    rw [Fintype.sum_unique,one_mul,withSite _ hi]; simp
  | succ n ih =>
    rw [history,pow_succ',← ih]
    exact chance_compose _ _ _ _ h

theorem generation (n : ℕ) (q : ℝ) :
    (a.history n).Bound q ↔ Profile (fun A => a.collisionProb A ^ n) q := by
  unfold Bound
  rw [profile]
  have e (A : Finset V) : sign A * chance (a.history n).K (a.history n).f A =
      sign A * a.collisionProb A ^ n := by
    by_cases h : A.Nonempty
    · exact congrArg (sign A * ·) (a.trace_chance n h)
    simp [not_nonempty_iff_eq_empty.mp h,sign]
  simp only [Profile,e]

end Plan
end Recomb
#print axioms Recomb.Plan.trace_kernel
#print axioms Recomb.Plan.trace_chance
#print axioms Recomb.Plan.generation
