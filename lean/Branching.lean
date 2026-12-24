import Generator
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.RCLike.Basic

/-! The branching property. Given the blocks at time zero, the histories of the
blocks are independent, and the history of a block restricted to a set has the
law of the history started from one block. Products over the blocks of values
`a D` in a real or complex field are averaged. Both sides solve the same linear
differential equation. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V]

theorem parts_ext {P Q : Partition V}
    (h : ∀ g : Finset V → ℕ, g ∅ = 0 → ∑ X ∈ P.parts, g X = ∑ X ∈ Q.parts, g X) : P = Q := by
  refine Finpartition.ext (Finset.ext fun X => ?_)
  by_cases e : X = ∅
  · subst e
    exact iff_of_false P.bot_notMem Q.bot_notMem
  · have k := h (fun Z => if Z = X then 1 else 0) (if_neg (Ne.symm e))
    simp only [sum_ite_eq'] at k
    by_cases a : X ∈ P.parts <;> by_cases b : X ∈ Q.parts <;> simp [a,b] at k ⊢

variable [Nonempty V] {w : Partition V → ℝ}

theorem refineAt_whole (C : Partition V) : refineAt whole univ C = C := by
  refine parts_ext fun g z => ?_
  have h := prod_refineAt (M := Multiplicative ℕ) (whole : Partition V) (B := univ)
    (by rw [whole_parts]; exact mem_singleton_self _) C (fun X => Multiplicative.ofAdd (g X)) (by rw [z]; rfl)
  rw [whole_parts] at h
  have e : ({univ} : Finset (Finset V)).erase univ = ∅ := by simp
  rw [e,prod_empty,mul_one] at h
  simp only [inter_univ] at h
  exact h

variable {𝕜 : Type} [RCLike 𝕜]

/-- Mean of the product of the values at the blocks restricted to `B`, starting
from the partition `P`. -/
def branch (w : Partition V → ℝ) (a : Finset V → 𝕜) (t : ℝ) (P : Partition V) (B : Finset V) : 𝕜 :=
  ∑ R, trans w t P R • ∏ D ∈ R.parts, a (D ∩ B)

variable {a : Finset V → 𝕜}

theorem branch_zero (P : Partition V) (B : Finset V) :
    branch w a 0 P B = ∏ D ∈ P.parts, a (D ∩ B) := by
  classical
  unfold branch trans
  simp only [evolve_zero]
  rw [sum_eq_single P]
  · rw [atom_self,one_smul]
  · intro R _ h
    rw [atom_off (Ne.symm h),zero_smul]
  · simp

theorem branch_empty (hw : Prob w) (one : a ∅ = 1) (t : ℝ) (P : Partition V) :
    branch w a t P ∅ = 1 := by
  unfold branch
  simp only [inter_empty,one,prod_const_one]
  rw [← sum_smul]
  have h := evolve_sum w t (fun _ => 1) P
  simp only [mul_one] at h
  rw [← h,evolve_eigen (gen_one hw)]
  simp

theorem branch_deriv (w : Partition V → ℝ) (a : Finset V → 𝕜) (t : ℝ) (P : Partition V)
    (B : Finset V) : HasDerivAt (fun t => branch w a t P B)
      (∑ D ∈ P.parts, (∑ C, w C • branch w a t (refineAt P D C) B - branch w a t P B)) t := by
  have h : HasDerivAt (fun t => branch w a t P B)
      (∑ R, (∑ D ∈ P.parts, (∑ C, w C * trans w t (refineAt P D C) R - trans w t P R)) •
        ∏ D ∈ R.parts, a (D ∩ B)) t :=
    HasDerivAt.fun_sum (u := univ) fun R _ =>
      (evolve_backward w (atom R) P t).smul_const (∏ D ∈ R.parts, a (D ∩ B))
  refine h.congr_deriv ?_
  unfold branch
  simp only [sum_smul,sub_smul,smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_sub_distrib]
  congr 1
  rw [sum_comm]

/-- The product over the blocks of the means started from one block. -/
def apart (w : Partition V → ℝ) (a : Finset V → 𝕜) (t : ℝ) (P : Partition V) (B : Finset V) : 𝕜 :=
  ∏ D ∈ P.parts, branch w a t whole (D ∩ B)

/-- The factors of the other blocks. -/
def rest (w : Partition V → ℝ) (a : Finset V → 𝕜) (t : ℝ) (P : Partition V) (B D : Finset V) : 𝕜 :=
  ∏ E ∈ P.parts.erase D, branch w a t whole (E ∩ B)

theorem whole_deriv (w : Partition V → ℝ) (a : Finset V → 𝕜) (t : ℝ) (B : Finset V) :
    HasDerivAt (fun t => branch w a t whole B)
      (∑ C, w C • branch w a t C B - branch w a t whole B) t := by
  have h := branch_deriv w a t whole B
  rw [whole_parts,sum_singleton] at h
  simpa only [refineAt_whole] using h

theorem apart_deriv (w : Partition V → ℝ) (a : Finset V → 𝕜) (t : ℝ) (P : Partition V)
    (B : Finset V) : HasDerivAt (fun t => apart w a t P B)
      (∑ D ∈ P.parts, rest w a t P B D *
        (∑ C, w C • branch w a t C (D ∩ B) - branch w a t whole (D ∩ B))) t :=
  HasDerivAt.fun_finsetProd fun D _ => whole_deriv w a t (D ∩ B)

theorem apart_refine (hw : Prob w) (one : a ∅ = 1) (t : ℝ) (P : Partition V) {D : Finset V}
    (hD : D ∈ P.parts) (C : Partition V) (B : Finset V) :
    apart w a t (refineAt P D C) B = apart w a t C (D ∩ B) * rest w a t P B D := by
  unfold apart rest
  rw [prod_refineAt P hD C (fun X => branch w a t whole (X ∩ B))
    (by simpa using branch_empty hw one t whole)]
  simp only [inter_assoc]

/-- The difference of the two sides. -/
def gap (w : Partition V → ℝ) (a : Finset V → 𝕜) (t : ℝ) (x : Partition V × Finset V) : 𝕜 :=
  branch w a t x.1 x.2 - apart w a t x.1 x.2

theorem gap_deriv (hw : Prob w) (one : a ∅ = 1) (t : ℝ) (x : Partition V × Finset V) :
    HasDerivAt (fun t => gap w a t x)
      (∑ D ∈ x.1.parts, (∑ C, w C • gap w a t (refineAt x.1 D C,x.2) - gap w a t x -
        rest w a t x.1 x.2 D * ∑ C, w C • gap w a t (C,D ∩ x.2))) t := by
  obtain ⟨P,B⟩ := x
  refine ((branch_deriv w a t P B).sub (apart_deriv w a t P B)).congr_deriv ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun D hD => ?_
  have e : apart w a t P B = branch w a t whole (D ∩ B) * rest w a t P B D :=
    (mul_prod_erase P.parts _ hD).symm
  simp only [gap,smul_sub,sum_sub_distrib,apart_refine hw one t P hD]
  have f : ∑ C, w C • (apart w a t C (D ∩ B) * rest w a t P B D) =
      (∑ C, w C • apart w a t C (D ∩ B)) * rest w a t P B D := by
    rw [sum_mul]
    exact sum_congr rfl fun C _ => (smul_mul_assoc _ _ _).symm
  rw [f,e]
  ring

theorem gap_zero (P : Partition V) (B : Finset V) : gap w a 0 (P,B) = 0 := by
  rw [gap,branch_zero,sub_eq_zero]
  unfold apart
  refine prod_congr rfl fun D _ => ?_
  rw [branch_zero,whole_parts,prod_singleton,univ_inter]

theorem mean_norm (hw : Prob w) {g : Partition V → 𝕜} {M : ℝ} (h : ∀ C, ‖g C‖ ≤ M) :
    ‖∑ C, w C • g C‖ ≤ M := by
  calc
    _ ≤ ∑ C, ‖w C • g C‖ := norm_sum_le _ _
    _ ≤ ∑ C, w C * M := sum_le_sum fun C _ => by
      rw [norm_smul,Real.norm_of_nonneg (hw.nn C)]
      exact mul_le_mul_of_nonneg_left (h C) (hw.nn C)
    _ = M := by rw [← sum_mul,hw.sum,one_mul]

/-- The branching property of the ancestral partition. -/
theorem branching (hw : Prob w) (one : a ∅ = 1) {t : ℝ} (ht : 0 ≤ t) (P : Partition V)
    (B : Finset V) : branch w a t P B = ∏ D ∈ P.parts, branch w a t whole (D ∩ B) := by
  let size (s : ℝ) : ℝ := ∑ P : Partition V, ∑ B : Finset V, ∑ D ∈ P.parts, ‖rest w a s P B D‖
  have cont : Continuous size := by
    refine continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun B _ =>
      continuous_finsetSum _ fun D _ => Continuous.norm ?_
    unfold rest
    exact continuous_finsetProd _ fun E _ =>
      continuous_iff_continuousAt.mpr fun s => (whole_deriv w a s (E ∩ B)).continuousAt
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    cont.continuousOn
  have part (s : ℝ) (P : Partition V) (B : Finset V) :
      ∑ D ∈ P.parts, ‖rest w a s P B D‖ ≤ size s := by
    refine le_trans ?_ (single_le_sum (f := fun P : Partition V =>
      ∑ B : Finset V, ∑ D ∈ P.parts, ‖rest w a s P B D‖)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ P))
    exact single_le_sum (f := fun B : Finset V => ∑ D ∈ P.parts, ‖rest w a s P B D‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ B)
  have der (s : ℝ) := hasDerivAt_pi.mpr fun x => gap_deriv (a := a) hw one s x
  have z := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := gap w a) (K := 2 * Fintype.card V + M) (a := 0) (b := t)
    (fun s _ => (der s).continuousAt.continuousWithinAt)
    (fun s _ => (der s).hasDerivWithinAt)
    (funext fun x => gap_zero x.1 x.2) (fun s hs => ?_) t (Set.right_mem_Icc.mpr ht)
  · have g := congrFun z (P,B)
    exact sub_eq_zero.mp g
  · have hs' : s ∈ Set.Icc 0 t := Set.Ico_subset_Icc_self hs
    have m : size s ≤ M := (le_abs_self _).trans (hM s hs')
    have pos : 0 ≤ size s := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => norm_nonneg _
    have K : 0 ≤ 2 * (Fintype.card V : ℝ) + M := by
      have := pos.trans m
      positivity
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg K (norm_nonneg _))).mpr fun x => ?_
    obtain ⟨P,B⟩ := x
    let G := ‖gap w a s‖
    have hG : 0 ≤ G := norm_nonneg _
    have each (y : Partition V × Finset V) : ‖gap w a s y‖ ≤ G := norm_le_pi_norm (gap w a s) y
    have card : (P.parts.card : ℝ) ≤ Fintype.card V := by exact_mod_cast P.card_parts_le_card
    calc
      _ ≤ ∑ D ∈ P.parts, (G + G + ‖rest w a s P B D‖ * G) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun D _ => ?_)
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (mean_norm hw fun C => each _) (each _))) ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (mean_norm hw fun C => each _) (norm_nonneg _)
      _ = P.parts.card * (G + G) + (∑ D ∈ P.parts, ‖rest w a s P B D‖) * G := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_mul]
      _ ≤ Fintype.card V * (G + G) + M * G := by
        refine add_le_add (mul_le_mul_of_nonneg_right card (by linarith))
          (mul_le_mul_of_nonneg_right ((part s P B).trans m) hG)
      _ = _ := by ring

end Recomb
#print axioms Recomb.refineAt_whole
#print axioms Recomb.branch_deriv
#print axioms Recomb.gap_deriv
#print axioms Recomb.branching
