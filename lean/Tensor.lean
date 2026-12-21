import Hellinger

/-! A deterministic function of n independent copies has squared
Hellinger Lipschitz factor at most n. -/
noncomputable section
open Real Finset
namespace Recomb

theorem power_loss {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1) (n : ℕ) :
    1 - a^n ≤ (n:ℝ)*(1-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ lo hi (n:=n))) (sub_nonneg.mpr hi)]

variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J] {p q : X → ℝ}

def tensor (J : Type) [Fintype J] (p : X → ℝ) (v : J → X) := ∏ j, p (v j)

theorem prob_tensor (hp : Prob p) : Prob (tensor J p) := by
  constructor
  · exact fun v => prod_nonneg fun _ _ => hp.nn _
  unfold tensor
  rw [← Fintype.prod_sum (fun (_ : J) (i : X) => p i)]
  simp [hp.sum]

theorem affinity_tensor (hp : Prob p) (hq : Prob q) :
    affinity (tensor J p) (tensor J q) = (affinity p q)^Fintype.card J := by
  have lift (p : X → ℝ) (h : Prob p) (v : J → X) :
      √(tensor J p v) = ∏ j, √(p (v j)) := by
    apply (sqrt_eq_iff_mul_self_eq (prod_nonneg fun _ _ => h.nn _)
      (prod_nonneg fun _ _ => sqrt_nonneg _)).mpr
    simp only [← prod_mul_distrib,mul_self_sqrt (h.nn _)]
  unfold affinity
  simp only [lift _ hp,lift _ hq,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : J) (i : X) => √(p i)*√(q i))]
  simp

def reassemble (f : (J → X) → X) (p : X → ℝ) := push f (tensor J p)

theorem prob_reassemble (f : (J → X) → X) (hp : Prob p) : Prob (reassemble f p) :=
  prob_push (prob_tensor hp) f

theorem hd_lipschitz (f : (J → X) → X) (hp : Prob p) (hq : Prob q) :
    HD (reassemble f p) (reassemble f q) ≤ √(Fintype.card J:ℝ) * HD p q := by
  refine le_trans (hd_push (prob_tensor hp) (prob_tensor hq) f) ?_
  have lo : 0 ≤ affinity p q := sum_nonneg fun _ _ =>
    mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hi : affinity p q ≤ 1 := by nlinarith [sq_nonneg (HD p q),hd_sq p q,hd_aff hp hq]
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (hd_pos _ _))
  rw [mul_pow,hd_sq,hd_sq,sq_sqrt (Nat.cast_nonneg _),hd_aff hp hq,
    hd_aff (prob_tensor hp) (prob_tensor hq),affinity_tensor hp hq]
  linarith [power_loss lo hi (Fintype.card J)]

end Recomb
#print axioms Recomb.power_loss
#print axioms Recomb.prob_tensor
#print axioms Recomb.affinity_tensor
#print axioms Recomb.prob_reassemble
#print axioms Recomb.hd_lipschitz
