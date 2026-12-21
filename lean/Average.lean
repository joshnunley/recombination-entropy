import Fibre
import Mathlib.Tactic.Ring

/-! Sum twice over the atoms of the two partitions. -/
noncomputable section
open Finset
namespace Recomb.Law
variable {Ω V Y : Type} [Fintype Ω] [DecidableEq Ω]
  (L : Law Ω) (X : V → Ω → Y)

theorem exchange (S : Finset V) (U : Finset Ω) (k : Ω → ℝ) :
    ∑ w ∈ U, k w * L.mass X S w =
      ∑ v, L.p v * ∑ w ∈ U ∩ cell X S v, k w := by
  classical
  have eq (w : Ω) : cell X S w = univ.filter (fun v => w ∈ cell X S v) := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    exact flip X
  have val (w : Ω) : L.mass X S w = ∑ v, if w ∈ cell X S v then L.p v else 0 := by
    rw [mass,eq w,sum_filter]
  conv_lhs => simp only [val,mul_sum]
  conv_rhs => simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have e : U ∩ cell X S v = U.filter (· ∈ cell X S v) := by ext; simp
  rw [e,sum_filter]
  exact sum_congr rfl fun w _ => by split <;> simp [mul_comm]

variable [DecidableEq V]

theorem block (S T : Finset V) (u : Ω) :
    (∑ w ∈ cell X S u, L.p w / L.mass X (S ∪ T) w * L.mass X T w) ≤
      L.mass X (S ∩ T) u := by
  rw [L.exchange X T _ (fun w => L.p w / L.mass X (S ∪ T) w)]
  have e : L.mass X (S ∩ T) u =
      ∑ v, if v ∈ cell X (S ∩ T) u then L.p v else 0 := by
    rw [← sum_filter]
    simp [mass]
  rw [e]
  apply sum_le_sum
  intro v _
  by_cases ex : (cell X S u ∩ cell X T v).Nonempty
  · obtain ⟨w,hw⟩ := ex
    obtain ⟨hs,ht⟩ := mem_inter.mp hw
    obtain ⟨a,b⟩ := rectangle X hs ht
    rw [a,L.normalize X, mul_one, if_pos b]
  · rw [not_nonempty_iff_eq_empty.mp ex,sum_empty,mul_zero]
    split
    · exact (L.pos _).le
    · exact le_rfl

omit [DecidableEq Ω] in
theorem log_budget (S T : Finset V) :
    (∑ w, L.p w * ((L.mass X S w * L.mass X T w) /
      (L.mass X (S ∪ T) w * L.mass X (S ∩ T) w))) ≤ 1 := by
  classical
  let k := fun w => L.p w / L.mass X (S ∪ T) w * L.mass X T w *
    (L.mass X (S ∩ T) w)⁻¹
  calc
    _ = ∑ w, k w * L.mass X S w := sum_congr rfl fun w _ => by
      simp only [k, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 1 := by
      rw [L.exchange X S univ k, ← L.total]
      apply sum_le_sum
      intro u _
      rw [univ_inter]
      apply mul_le_of_le_one_right (L.pos u).le
      calc
        _ = (∑ w ∈ cell X S u, L.p w / L.mass X (S ∪ T) w * L.mass X T w) *
            (L.mass X (S ∩ T) u)⁻¹ := by
          rw [sum_mul]
          refine sum_congr rfl fun w hw => ?_
          rw [L.across X (nest X (inter_subset_left (s₂ := T)) hw)]
        _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (L.positive _ _ _), one_mul]
          exact L.block _ _ _ _

end Recomb.Law
#print axioms Recomb.Law.exchange
#print axioms Recomb.Law.block
#print axioms Recomb.Law.log_budget
