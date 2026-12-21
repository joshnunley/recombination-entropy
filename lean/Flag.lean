import Mixture

/-! A single common output at a likely parental input suffices to
control the extra information in the mixture. -/
noncomputable section
open Finset
namespace Recomb
variable {I Ω V Y : Type} [Fintype I] [Fintype Ω] [Fintype V] (w : Law I) (L : Law Ω)
  (A : I → V → Ω → Y)

theorem Law.small (u : Ω) : L.p u ≤ 1 :=
  (single_le_sum (f := L.p) (fun t _ => (L.pos t).le) (mem_univ u)).trans L.total.le

def uncertainty := ∑ r, w.p r * -Real.log (w.p r)

theorem nonnegative : 0 ≤ uncertainty w :=
  sum_nonneg fun r _ => mul_nonneg (w.pos _).le
    (neg_nonneg.mpr (Real.log_nonpos (w.pos _).le (w.small r)))

theorem common_atom (x : Ω) (agree : ∀ r s i, A r i x = A s i x) (r : I) :
    L.p x ≤ (L.joint w).mass (hide A) univ (r,x) := by
  rw [← Law.at_observed,mixture]
  calc
    _ = ∑ s, w.p s * L.p x := by rw [← sum_mul,w.total,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (w.pos s).le
      have eq : (fun i => hide A i (r,x)) = (fun i => A s i x) := funext (agree r s)
      rw [eq,Law.at_observed]
      exact single_le_sum (fun v _ => (L.pos v).le) (Law.self (A s) univ x)

theorem overhead (x : Ω) (agree : ∀ r s i, A r i x = A s i x) :
    (L.joint w).H (hide A) univ ≤
    (∑ r, w.p r * L.H (A r) univ) + -Real.log (L.p x) + (1-L.p x)*uncertainty w := by
  classical
  let m := (L.joint w).mass (hide A) univ
  let a := -Real.log (L.p x)
  have ca : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos (L.pos _).le (L.small x))
  have step (r : I) (u : Ω) : -Real.log (m (r,u)) ≤
      -Real.log (L.mass (A r) univ u) + a + (-Real.log (w.p r) -
        if u = x then -Real.log (w.p r) else 0) := by
    by_cases e : u = x
    · subst u
      have le : L.mass (A r) univ x ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => (L.pos i).le)).trans L.total.le
      simp only [if_true,sub_self,add_zero]
      exact le_trans (neg_le_neg (Real.log_le_log (L.pos x) (common_atom w L A x agree r)))
        (le_add_of_nonneg_left (neg_nonneg.mpr (Real.log_nonpos (L.positive _ _ _).le le)))
    rw [if_neg e,sub_zero]
    have lo : Real.log (w.p r * L.mass (A r) univ u) ≤ Real.log (m (r,u)) :=
      Real.log_le_log (mul_pos (w.pos r) (L.positive _ _ _)) (dominated w L A univ r u)
    rw [Real.log_mul (w.pos r).ne' (L.positive _ _ _).ne'] at lo
    linarith
  have row (r : I) :
      (∑ u, L.p u * -Real.log (m (r,u))) ≤ L.H (A r) univ + a + (1-L.p x)* -Real.log (w.p r) := by
    refine le_trans (sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (step r u) (L.pos _).le)) ?_
    simp only [Law.H,mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,
      ← sum_mul,L.total,one_mul,sum_ite_eq',mem_univ,if_true]
    exact le_of_eq (by ring)
  unfold Law.H
  rw [Law.split]
  refine le_trans (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (row r) (w.pos _).le) ?_
  have id (r : I) : w.p r * ((1-L.p x) * -Real.log (w.p r)) =
      (1-L.p x) * (w.p r * -Real.log (w.p r)) := by ring
  simp only [uncertainty,mul_add,id,sum_add_distrib,← sum_mul,← mul_sum,w.total,one_mul]
  exact le_rfl

end Recomb
#print axioms Recomb.common_atom
#print axioms Recomb.overhead
