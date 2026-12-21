import Error

/-! Exact criterion, with an actual two-valued counterexample to
every smaller proposed bound. No optimizer is assumed to exist. -/
noncomputable section
open Finset
namespace Recomb

theorem small_coin {δ : ℝ} (gap : 0 < δ) (C : ℝ) :
    ∃ L : Law Bool, 2*L.p true ≤ 1 ∧ 0 < uncertainty L ∧ C * L.p true < δ * uncertainty L := by
  let a := max 1 (C/δ + 1)
  have big : 1 ≤ a := le_max_left ..
  have e : C < δ*a := by
    rw [mul_comm,← div_lt_iff₀ gap]
    exact lt_of_lt_of_le (by linarith : C/δ < C/δ + 1) (le_max_right ..)
  let u := Real.exp (-a)
  have lo : 0 < u := Real.exp_pos _
  have hi : 2*u ≤ 1 := by
    rw [show u = (Real.exp a)⁻¹ from Real.exp_neg _,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos a)]
    linarith [Real.add_one_le_exp a]
  let L := coin u lo (by linarith)
  have A : u * a ≤ uncertainty L := by
    apply le_trans _ (single_le_sum (f := fun r => L.p r * -Real.log (L.p r))
      (fun r _ => mul_nonneg (L.pos _).le
        (neg_nonneg.mpr (Real.log_nonpos (L.pos _).le (L.small r)))) (mem_univ true))
    change u * a ≤ u * -Real.log (Real.exp (-a))
    rw [Real.log_exp,neg_neg]
  refine ⟨L,hi,(mul_pos lo (by linarith : 0 < a)).trans_le A,?_⟩
  change C*u < _
  exact (mul_lt_mul_of_pos_right e lo).trans_le
    (by rw [mul_assoc,mul_comm a]; exact mul_le_mul_of_nonneg_left A gap.le)

variable {I V J : Type} [Fintype I] [Fintype V] [Fintype J] [DecidableEq V] [DecidableEq J]
    {K : Law I} {f : I → V → J} {q : ℝ}

theorem witness (S : Finset V) (hs : 2 ≤ S.card)
    (lt : q * (S.card - 1 : ℝ) < (S.card : ℝ) - expect K f S) :
    ∃ L : Law Bool, 0 < total (L.H (repeatOn S)) ∧
      q * total (L.H (repeatOn S)) < total (out K f L (repeatOn S)) := by
  obtain ⟨L,hi,pos,gap⟩ := small_coin (sub_pos.mpr lt) (allowance K (Fintype.card J))
  refine ⟨L,?_⟩
  rw [starting _ _ (card_pos.mp (by omega))]
  have h : (1 : ℝ) < S.card := by exact_mod_cast (show 1 < S.card by omega)
  refine ⟨mul_pos (sub_pos.mpr h) pos, ?_⟩
  linarith [hidden K f L S hi]

def Universal (K : Law I) (f : I → V → J) (q : ℝ) :=
  ∀ (Ω : Type) [Fintype Ω] (L : Law Ω) (Y : Type) (X : V → Ω → Y),
    0 < total (L.H X) → total (out K f L X) ≤ q * total (L.H X)

theorem sharp : Universal K f q ↔ Controls K f q := by
  constructor
  · intro good S hs
    by_contra! e
    obtain ⟨L,pos,fail⟩ := witness S hs e
    exact fail.not_ge (good Bool L Bool (repeatOn S) pos)
  exact fun h _ _ _ _ _ _ => contraction _ _ _ _ h

end Recomb
#print axioms Recomb.small_coin
#print axioms Recomb.witness
#print axioms Recomb.sharp
