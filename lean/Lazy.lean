import Subdivision

/-! Iteration of an occasionally inactive split, allowing the two
deterministic endpoints as well. -/
noncomputable section
open Finset
namespace Recomb
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]
  {K : Law I} {f : I → V → J} {c u : ℝ}

theorem lazy_profile (test : Controls K f c) (hc : 0 ≤ c) (lo : 0 ≤ u) (hi : u ≤ 1) (n : ℕ) :
    Profile (fun A => (1+(chance K f A-1)*u)^n) ((1+(c-1)*u)^n) := by
  induction n with
  | zero =>
    intro S hs
    simp [alt,card_pos.mp (show 0 < S.card by omega)]
  | succ n ih =>
    let z := fun A => (1+(chance K f A-1)*u)^n
    let q := (1+(c-1)*u)^n
    have nn : 0 ≤ q := pow_nonneg (by nlinarith) _
    have h := ih.step nn test
    intro S hs
    have b := add_le_add (mul_le_mul_of_nonneg_right (ih S hs) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_right (h S hs) lo)
    have e (A : Finset V) : sign A * (1+(chance K f A-1)*u)^(n+1) =
        sign A * z A * (1-u) + sign A * (z A * chance K f A) * u := by
      unfold z; rw [pow_succ]; ring
    simp only [e,sum_add_distrib,← sum_mul]
    refine le_trans b ?_
    rw [pow_succ _ n]; exact le_of_eq (by ring)

end Recomb
#print axioms Recomb.lazy_profile
