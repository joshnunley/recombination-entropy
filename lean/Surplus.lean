import Minorant
import Shannon

/-! The static bound as a family of subset tests, including
the empty set, singletons and possibly repeated partitions. -/
noncomputable section
open Finset
namespace Recomb
variable {I V J : Type} [Fintype I] [Fintype V] [Fintype J]
  [DecidableEq V] [DecidableEq J]

def part (f : V → J) (j : J) := univ.filter fun i => f i = j

def singles (h : Finset V → ℝ) := ∑ i, h {i}
def total (h : Finset V → ℝ) := singles h - h univ
def blockSum (w : Law I) (f : I → V → J) (h : Finset V → ℝ) :=
  ∑ r, w.p r * ∑ j, h (part (f r) j)
def slack (w : Law I) (f : I → V → J) (q : ℝ) (h : Finset V → ℝ) :=
  q * total h - (singles h - blockSum w f h)

def occupied (f : V → J) (S : Finset V) := (S.image f).card
def expect (w : Law I) (f : I → V → J) (S : Finset V) :=
  ∑ r, w.p r * (occupied (f r) S : ℝ)
def Controls (w : Law I) (f : I → V → J) (q : ℝ) :=
  ∀ S : Finset V, 2 ≤ S.card → (S.card : ℝ) - expect w f S ≤ q * (S.card - 1 : ℝ)

theorem hit_sum (S : Finset V) : singles (hit S) = S.card := by
  have e (i : V) : (S ∩ {i}).Nonempty ↔ i ∈ S := by simp [Finset.Nonempty]
  simp [singles,hit,e]

theorem hits (f : V → J) (S : Finset V) :
    (∑ j, hit S (part f j)) = occupied f S := by
  have e (j : J) : (S ∩ part f j).Nonempty ↔ j ∈ S.image f := by
    simp [Finset.Nonempty,part]
  have z : univ.filter (fun j => j ∈ S.image f) = S.image f := by ext; simp
  simp only [hit,e,occupied,sum_boole,z]

variable {w : Law I} {f : I → V → J} {q : ℝ}

theorem Controls.test (h : Controls w f q) : Test (slack w f q) := by
  constructor
  · intro a b
    simp only [slack,blockSum,singles,total,sum_add_distrib,mul_add]; ring
  · intro a b
    simp only [slack,blockSum,total,singles,← mul_sum]
    have m (r : I) : w.p r * (a * ∑ j, b (part (f r) j)) =
        a * (w.p r * ∑ j, b (part (f r) j)) := by ring
    simp only [m,← mul_sum]; ring
  · intro a b ab full single
    have l : blockSum w f a ≤ blockSum w f b := sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => ab _) (w.pos r).le
    unfold slack total singles
    simp only [full,single]
    linarith
  intro S
  have e : blockSum w f (hit S) = expect w f S := by simp [blockSum,expect,hits]
  rw [slack,total,hit_sum,e]
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp [hit,expect,occupied]
  have hy : hit S univ = 1 := by simp [hit,ne]
  rw [hy]
  by_cases big : 2 ≤ S.card
  · exact sub_nonneg.mpr (h S big)
  have one := card_pos.mpr ne
  obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  simp [expect,occupied,w.total]

theorem Controls.bound (test : Controls w f q) {h : Finset V → ℝ} (sub : Submod h)
    (inc : Monotone h) : singles h - blockSum w f h ≤ q * total h :=
  sub_nonneg.mp (test.test.polymatroid h sub inc)

end Recomb
#print axioms Recomb.hits
#print axioms Recomb.Controls.test
#print axioms Recomb.Controls.bound
