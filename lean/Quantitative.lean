import Regular

/-! Combine the restricted contraction, Hellinger estimate and
selector identity into a finite gap for every admissible law. -/
noncomputable section
open Finset Real
namespace Recomb
variable {V Y I Ω : Type} [DecidableEq V] [Fintype V] [Fintype Y] [Fintype I] [Fintype Ω]
  (D : Finset V) (K : Law I) (f : I → V → V) (L : Law Ω) (X : V → Ω → Y)

theorem subset_total : onSet D (L.H X) ≤ total (L.H X) := by
  let p := array L X
  have hp := array_prob L X
  rw [← array_ent L X]
  apply sub_nonneg.mp
  rw [← remove D hp]
  have hρ := prob_push (prob_ind hp (prob_block id hp)) (paste D)
  refine le_trans ?_ (entropy_lower hp hρ ?_)
  · exact sum_nonneg fun _ _ => sq_nonneg _
  intro y hz
  by_contra h
  have a (S : Finset V) : 0 < cyl p S y :=
    (lt_of_le_of_ne (hp.nn y) (Ne.symm h)).trans_le (cyl_ge hp _ y)
  change attachTo D p (blockLaw id p) y = 0 at hz
  rw [attach_value,prod_cyl _ hp] at hz
  exact (mul_pos (a D) (prod_pos fun i _ => a _)).ne' hz

variable {c d ε : ℝ}
theorem quantitative (hc : c < 1) (t : Controls K f c) (s : Local D K f d)
    (lo : 0 < ε) (hi : ε ≤ 1) (floor : Floor (array L X) D ε) :
    total (out K f L X) ≤ d * onSet D (L.H X) + coefficient K V ε * cost K f (array L X) := by
  have b := residual D K f hc t (array_prob L X) lo hi floor
  rw [array_out] at b
  linarith only [b,restricted D K f L X s]

theorem finite_gap (hc : c < 1) (t : Controls K f c) (s : Local D K f d)
    (lo : 0 < ε) (hi : ε ≤ 1) (floor : Floor (array L X) D ε) (pos : 0 < total (L.H X)) :
    (c-d) / (1 + coefficient K V ε) ≤ c - total (out K f L X) / total (L.H X) := by
  have a : 0 ≤ coefficient K V ε := by
    have := log_nonneg ((one_le_inv₀ lo).mpr hi)
    unfold coefficient; positivity
  have b := quantitative D K f L X hc t s lo hi floor
  have w := mul_le_mul_of_nonneg_left (charge K f L X t) a
  have z := mul_le_mul_of_nonneg_left (subset_total D L X) s.1
  have e : c - total (out K f L X) / total (L.H X) =
      (c * total (L.H X) - total (out K f L X)) / total (L.H X) := by
    rw [sub_div,mul_div_cancel_right₀ _ pos.ne']
  rw [e,div_le_div_iff₀ (by positivity) pos]
  linarith only [b,w,z]

theorem marginal_gap (hc : c < 1) (t : Controls K f c) (lo : 0 < ε) (hi : ε ≤ 1)
    (floor : Floor (array L X) ∅ ε) (pos : 0 < total (L.H X)) :
    c / (1 + coefficient K V ε) ≤ c - total (out K f L X) / total (L.H X) := by
  have h : Local ∅ K f 0 := by
    refine ⟨le_rfl,fun S hs card => ?_⟩
    simp [subset_empty.mp hs] at card
  simpa only [sub_zero] using finite_gap ∅ K f L X hc t h lo hi floor pos

end Recomb
#print axioms Recomb.subset_total
#print axioms Recomb.quantitative
#print axioms Recomb.finite_gap
#print axioms Recomb.marginal_gap
