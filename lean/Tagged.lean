import FullSet

/-! Size bias and both deterministic tails of the transition bracket. -/
noncomputable section
open Finset
namespace Recomb

def bracket (n : ℕ) (p : ℝ) := 1 - (1-(1-p)^n)/(n*p)

theorem two_bounds {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) :
    (n:ℝ)*p - n*(n-1:ℝ)*p^2/2 ≤ 1-(1-p)^n ∧ 1-(1-p)^n ≤ n*p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ _ n]
    constructor
    · linarith [ih.1,mul_le_mul_of_nonneg_right ih.2 lo]
    linarith [ih.2,mul_nonneg lo (sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr hi) (sub_le_self 1 lo) (n:=n)))]

theorem tails {p : ℝ} (lo : 0 < p) (hi : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    max 0 (1 - 1/(n*p)) ≤ bracket n p ∧ bracket n p ≤ min 1 (n*p/2) := by
  have pos : 0 < (n:ℝ)*p := by positivity
  have cut := two_bounds lo.le hi n
  have a := pow_nonneg (sub_nonneg.mpr hi) n
  have b := pow_le_one₀ (sub_nonneg.mpr hi) (sub_le_self 1 lo.le) (n:=n)
  unfold bracket
  rw [max_le_iff,le_min_iff]
  exact ⟨⟨sub_nonneg.mpr ((div_le_one pos).mpr cut.2),
    sub_le_sub le_rfl (div_le_div_of_nonneg_right (by linarith) pos.le)⟩,
    ⟨sub_le_self _ (div_nonneg (sub_nonneg.mpr b) pos.le),by
      rw [sub_le_comm,le_div_iff₀ pos]
      linarith [cut.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg p)]⟩⟩

theorem tagged {J : Type} [Fintype J] (L : Law J) {n : ℕ} (hn : 0 < n) :
    fraction L n = (n:ℝ)/(n-1:ℝ) * ∑ j, L.p j * bracket n (L.p j) := by
  have e (j : J) : (n:ℝ) * (L.p j * bracket n (L.p j)) =
      n*L.p j - (1-(1-L.p j)^n) := by
    have := L.pos j
    unfold bracket; field_simp
  rw [div_mul_eq_mul_div,mul_sum]
  simp only [e,sum_sub_distrib,← mul_sum,L.total,mul_one,fraction,occupiedMean]

end Recomb
#print axioms Recomb.two_bounds
#print axioms Recomb.tails
#print axioms Recomb.tagged
