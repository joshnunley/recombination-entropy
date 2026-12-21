import Occupancy

/-! Conditional on any fixed tree, the full set is a maximizer. -/
noncomputable section
open Finset
namespace Recomb
variable {J : Type} [Fintype J] (L : Law J)

theorem prob_one (j : J) : L.p j ≤ 1 :=
  le_trans (single_le_sum (f:=L.p) (fun i _ => (L.pos i).le) (mem_univ j)) L.total.le

def increment (n : ℕ) := occupiedMean L (n+1) - occupiedMean L n

theorem falling (n : ℕ) : increment L (n+1) ≤ increment L n := by
  simp only [increment,occupiedMean,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [pow_succ _ (n+1),pow_succ]
  linarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr (prob_one L j)) n) (sq_nonneg (L.p j))]

theorem average_step {n : ℕ} (h : 1 ≤ n) :
    (n-1:ℝ)*increment L n ≤ occupiedMean L n - 1 := by
  induction n, h using Nat.le_induction with
  | base => simp [occupiedMean,L.total]
  | succ n h ih =>
    have nn : (0:ℝ) ≤ n := by positivity
    have b := mul_le_mul_of_nonneg_left (falling L n) nn
    rw [Nat.cast_succ]
    unfold increment at *
    linarith

def fraction (n : ℕ) := ((n:ℝ) - occupiedMean L n)/(n-1:ℝ)

theorem full_set {s n : ℕ} (hs : 2 ≤ s) (hn : s ≤ n) : fraction L s ≤ fraction L n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    refine ih.trans ?_
    have p : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    unfold fraction
    rw [Nat.cast_succ,div_le_div_iff₀ (by linarith) (by linarith)]
    have e := average_step L (n:=n) (by omega)
    unfold increment at e; linarith

variable [DecidableEq J]

theorem iid_sharp (V : Type) [Fintype V] [DecidableEq V] (h : 2 ≤ Fintype.card V) (q : ℝ) :
    Universal (L.copies V) id q ↔ fraction L (Fintype.card V) ≤ q := by
  rw [sharp]
  constructor
  · intro b
    have p : (1:ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
    have v := b univ (by simpa using h)
    rw [iid,card_univ] at v
    exact (div_le_iff₀ (sub_pos.mpr p)).mpr v
  intro b S hs
  have p : (1:ℝ) < S.card := by exact_mod_cast (show 1 < S.card by omega)
  rw [iid]
  exact (div_le_iff₀ (sub_pos.mpr p)).mp ((full_set L hs (card_le_univ S)).trans b)

end Recomb
#print axioms Recomb.prob_one
#print axioms Recomb.falling
#print axioms Recomb.average_step
#print axioms Recomb.full_set
#print axioms Recomb.iid_sharp
