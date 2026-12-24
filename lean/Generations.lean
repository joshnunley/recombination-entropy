import Refine
import Alternating
import Static

/-! Theorem 5 in discrete time. The coefficient of the law of the ancestral
partition is the maximum over sets of an alternating sum of the probabilities
of staying together. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {w : Partition V → ℝ}

/-- The alternating sum for one set, divided by its size minus one. The sign is
zero for sets with fewer than two sites. -/
def altPrice (z : Finset V → ℝ) (S : Finset V) : ℝ :=
  (∑ A ∈ S.powerset, sign A * z A) / (S.card - 1)

/-- The right side of (9), a maximum over the sets with at least two sites. -/
def timeProfile (z : Finset V → ℝ) : ℝ :=
  if h : (tests (univ : Finset V)).Nonempty then (tests univ).sup' h (altPrice z) else 0

theorem inside_uses (P : Partition V) (S : Finset V) :
    ∑ A ∈ S.powerset, sign A * inside P A = S.card - meets P S := by
  have sizes : ∑ B ∈ P.parts, ((S ∩ B).card : ℝ) = S.card := by
    have h := P.sum_card_parts
    have r := Finpartition.sum_restrict P (subset_univ S) (fun X => X.card) card_empty
    rw [(P.restrict (subset_univ S)).sum_card_parts] at r
    have e : ∑ B ∈ P.parts, (S ∩ B).card = S.card := by
      rw [r]
      exact sum_congr rfl fun B _ => congrArg card (inter_comm S B)
    exact_mod_cast e
  unfold inside
  simp only [mul_sum]
  rw [sum_comm]
  simp only [block_alt,sum_sub_distrib,sizes,sum_hit]

/-- Inclusion-exclusion within each block, summed over the blocks. -/
theorem joined_uses (hw : Prob w) (S : Finset V) :
    ∑ A ∈ S.powerset, sign A * joined w A = S.card - meanMeets w S := by
  unfold joined
  simp only [mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (sign _) (w _),← mul_sum,inside_uses,mul_sub,sum_sub_distrib,
    ← sum_mul,hw.sum,one_mul]
  rfl

theorem price_joined (hw : Prob w) (S : Finset V) : price w S = altPrice (joined w) S := by
  rw [price,altPrice,joined_uses hw]

theorem coef_profile (hw : Prob w) : coef w univ = timeProfile (joined w) := by
  have e : price w = altPrice (joined w) := funext (price_joined hw)
  rw [coef,timeProfile,e]

theorem alt_congr {z z' : Finset V → ℝ} (h : ∀ A : Finset V, 2 ≤ A.card → z A = z' A)
    (S : Finset V) : altPrice z S = altPrice z' S := by
  unfold altPrice
  congr 1
  refine sum_congr rfl fun A _ => ?_
  by_cases c : 2 ≤ A.card
  · rw [h A c]
  · simp [sign,c]

theorem profile_congr {z z' : Finset V → ℝ} (h : ∀ A : Finset V, 2 ≤ A.card → z A = z' A) :
    timeProfile z = timeProfile z' := by
  have e : altPrice z = altPrice z' := funext (alt_congr h)
  rw [timeProfile,timeProfile,e]

variable [Nonempty V]

/-- Law of the ancestral partition after `m` generations. -/
def generation (w : Partition V → ℝ) : ℕ → Partition V → ℝ
  | 0 => atom whole
  | m + 1 => comp (generation w m) w

theorem prob_generation (hw : Prob w) (m : ℕ) : Prob (generation w m) := by
  induction m with
  | zero => exact prob_atom _
  | succ m ih => exact prob_comp ih hw

theorem atom_expect {X : Type} [Fintype X] (a : X) (F : X → ℝ) : ∑ x, atom a x * F x = F a := by
  classical
  simp [atom]

theorem joined_generation (hw : Prob w) (m : ℕ) {A : Finset V} (hA : A.Nonempty) :
    joined (generation w m) A = joined w A ^ m := by
  induction m with
  | zero =>
      rw [pow_zero,joined,generation,atom_expect,inside_whole]
  | succ m ih => rw [generation,joined_comp _ hw hA,ih,pow_succ]

variable {Y : V → Type} [∀ i, Fintype (Y i)] {p : (∀ i, Y i) → ℝ}

theorem split_top (p : (∀ i, Y i) → ℝ) : splitLaw whole p = p := by
  funext y
  rw [splitLaw,whole_parts,prod_singleton,marg_univ]

/-- The representation by the ancestral partition in discrete time. -/
theorem generation_rep (hw : Prob w) (hp : Prob p) (m : ℕ) :
    (recomb w)^[m] p = recomb (generation w m) p := by
  induction m generalizing p with
  | zero =>
      funext y
      rw [Function.iterate_zero_apply,recomb,generation,atom_expect whole fun P => splitLaw P p y,
        split_top]
  | succ m ih => rw [Function.iterate_succ_apply,ih (prob_recomb hw hp),generation,recomb_comp _ hw hp]

/-- The profile in generation `m`. -/
def discreteProfile (w : Partition V → ℝ) (m : ℕ) : ℝ := timeProfile fun A => joined w A ^ m

theorem coef_generation (hw : Prob w) (m : ℕ) :
    coef (generation w m) univ = discreteProfile w m := by
  rw [coef_profile (prob_generation hw m)]
  refine profile_congr fun A hA => joined_generation hw m (card_pos.mp (by omega))

/-- Theorem 5, equation (9) in discrete time. -/
theorem discrete_supremum [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) (m : ℕ) :
    IsLUB {r | ∃ p : (∀ i, Y i) → ℝ, Prob p ∧ 0 < TC p ∧ TC ((recomb w)^[m] p) / TC p = r}
      (discreteProfile w m) := by
  rw [← coef_generation hw]
  have h := supremum (Y := Y) hV (prob_generation hw m)
  convert h using 5 with r p
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,by rw [← generation_rep hw a,c]⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,by rw [generation_rep hw a,c]⟩

end Recomb
#print axioms Recomb.inside_uses
#print axioms Recomb.price_joined
#print axioms Recomb.coef_profile
#print axioms Recomb.joined_generation
#print axioms Recomb.generation_rep
#print axioms Recomb.discrete_supremum
