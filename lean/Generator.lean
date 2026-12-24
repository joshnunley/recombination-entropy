import Generations
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! The ancestral partition in continuous time. Every block rings at rate one
and is refined by an independent partition when it rings. The transition
probabilities are the exponential of the generator. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {w : Partition V → ℝ}

/-- Refine only the block `B`. -/
def refineAt (P : Partition V) (B : Finset V) (C : Partition V) : Partition V :=
  refine P fun D => if D = B then C else whole

theorem prod_refineAt {M : Type} [CommMonoid M] (P : Partition V) {B : Finset V} (hB : B ∈ P.parts)
    (C : Partition V) (g : Finset V → M) (z : g ∅ = 1) :
    ∏ X ∈ (refineAt P B C).parts, g X = (∏ D ∈ C.parts, g (D ∩ B)) * ∏ X ∈ P.parts.erase B, g X := by
  rw [refineAt,prod_refine P _ g z,← mul_prod_erase P.parts _ hB,if_pos rfl]
  congr 1
  refine prod_congr rfl fun X hX => ?_
  rw [if_neg (mem_erase.mp hX).1,whole_parts,prod_singleton,univ_inter]

theorem inside_refineAt (P : Partition V) {B : Finset V} (hB : B ∈ P.parts) (C : Partition V)
    {A : Finset V} (hA : A.Nonempty) : inside (refineAt P B C) A =
      inside P A - if A ⊆ B then 1 - inside C A else 0 := by
  rw [refineAt,inside_refine P _ hA,inside,← add_sum_erase P.parts _ hB,
    ← add_sum_erase P.parts (fun D => if A ⊆ D then (1 : ℝ) else 0) hB,if_pos rfl]
  have e : ∑ D ∈ P.parts.erase B, (if A ⊆ D then inside (if D = B then C else whole) A else 0) =
      ∑ D ∈ P.parts.erase B, if A ⊆ D then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun D hD => ?_
    rw [if_neg (mem_erase.mp hD).1,inside_whole]
  rw [e]
  split_ifs <;> ring

/-- The generator. -/
def gen (w : Partition V → ℝ) : (Partition V → ℝ) →ₗ[ℝ] (Partition V → ℝ) where
  toFun F P := ∑ B ∈ P.parts, (∑ C, w C * F (refineAt P B C) - F P)
  map_add' F G := by
    funext P
    simp only [Pi.add_apply,mul_add,sum_add_distrib,sum_sub_distrib]
    ring
  map_smul' a F := by
    funext P
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [mul_sub,mul_sum]
    congr 1
    exact sum_congr rfl fun C _ => by ring

theorem gen_apply (w F : Partition V → ℝ) (P : Partition V) :
    gen w F P = ∑ B ∈ P.parts, (∑ C, w C * F (refineAt P B C) - F P) := rfl

abbrev Operator (V : Type) [Fintype V] [DecidableEq V] :=
  (Partition V → ℝ) →L[ℝ] (Partition V → ℝ)

def genC (w : Partition V → ℝ) : Operator V := LinearMap.toContinuousLinearMap (gen w)

theorem genC_apply (w F : Partition V → ℝ) : genC w F = gen w F := rfl

/-- The semigroup of the ancestral partition. -/
def evolve (w : Partition V → ℝ) (t : ℝ) : Operator V := NormedSpace.exp (t • genC w)

theorem evolve_zero (F : Partition V → ℝ) : evolve w 0 F = F := by
  rw [evolve,zero_smul,NormedSpace.exp_zero]
  rfl

theorem evolve_backward (w F : Partition V → ℝ) (P : Partition V) (t : ℝ) :
    HasDerivAt (fun t => evolve w t F P) (gen w (evolve w t F) P) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (genC w) t
  have g := h.clm_apply (hasDerivAt_const t F)
  rw [map_zero,add_zero] at g
  exact hasDerivAt_pi.mp g P

theorem evolve_forward (w F : Partition V → ℝ) (P : Partition V) (t : ℝ) :
    HasDerivAt (fun t => evolve w t F P) (evolve w t (gen w F) P) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (genC w) t
  have g := h.clm_apply (hasDerivAt_const t F)
  rw [map_zero,add_zero] at g
  exact hasDerivAt_pi.mp g P

/-- Eigenvectors of the generator evolve by scalars. -/
theorem evolve_eigen {F : Partition V → ℝ} {c : ℝ} (h : gen w F = c • F) (t : ℝ)
    (P : Partition V) : evolve w t F P = Real.exp (t * c) * F P := by
  let g (s : ℝ) := Real.exp (-(s * c)) * evolve w s F P
  have d (s : ℝ) : HasDerivAt g 0 s := by
    have a : HasDerivAt (fun s => Real.exp (-(s * c))) (Real.exp (-(s * c)) * -(1 * c)) s :=
      (((hasDerivAt_id s).mul_const c).neg).exp
    have b := evolve_forward w F P s
    rw [h,map_smul,Pi.smul_apply,smul_eq_mul] at b
    exact (a.fun_mul b).congr_deriv (by ring)
  have k := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simp only [g,zero_mul,neg_zero,Real.exp_zero,one_mul,evolve_zero] at k
  rw [← k,← mul_assoc,← Real.exp_add]
  simp

theorem gen_one (hw : Prob w) : gen w (fun _ => 1) = (0 : ℝ) • fun _ => 1 := by
  funext P
  simp [gen_apply,hw.sum]

theorem gen_inside (hw : Prob w) {A : Finset V} (hA : A.Nonempty) :
    gen w (fun P => inside P A) = (-(1 - joined w A)) • fun P => inside P A := by
  funext P
  rw [gen_apply,Pi.smul_apply,smul_eq_mul]
  have e : ∀ B ∈ P.parts, ∑ C, w C * inside (refineAt P B C) A - inside P A =
      -(1 - joined w A) * if A ⊆ B then 1 else 0 := by
    intro B hB
    simp only [inside_refineAt P hB _ hA,mul_sub,sum_sub_distrib,← sum_mul,hw.sum,one_mul]
    split_ifs
    · simp only [mul_sub,mul_one,sum_sub_distrib,hw.sum]
      unfold joined
      ring
    · simp
  rw [sum_congr rfl e,← mul_sum]
  rfl

section positive
variable (V) in
/-- The rate of all clocks together is at most the number of sites. -/
def shifted (w : Partition V → ℝ) : Operator V := genC w + (Fintype.card V : ℝ) • 1

theorem shifted_nonneg (hw : Prob w) {F : Partition V → ℝ} (hF : ∀ P, 0 ≤ F P) (P : Partition V) :
    0 ≤ shifted V w F P := by
  have e : shifted V w F P = ∑ B ∈ P.parts, ∑ C, w C * F (refineAt P B C) +
      ((Fintype.card V : ℝ) - P.parts.card) * F P := by
    change gen w F P + (Fintype.card V : ℝ) * F P = _
    rw [gen_apply,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [e]
  have c : (P.parts.card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast P.card_parts_le_card
  exact add_nonneg (sum_nonneg fun B _ => sum_nonneg fun C _ => mul_nonneg (hw.nn C) (hF _))
    (mul_nonneg (sub_nonneg.mpr c) (hF P))

theorem shifted_exp (hw : Prob w) {F : Partition V → ℝ} (hF : ∀ P, 0 ≤ F P) {t : ℝ} (ht : 0 ≤ t)
    (P : Partition V) : 0 ≤ NormedSpace.exp (t • shifted V w) F P := by
  have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • shifted V w)
  have r := Pi.hasSum.mp (s.mapL (ContinuousLinearMap.apply ℝ (Partition V → ℝ) F)) P
  refine r.nonneg fun n => ?_
  have pw (n : ℕ) (P : Partition V) : 0 ≤ ((t • shifted V w) ^ n) F P := by
    induction n generalizing P with
    | zero => exact hF P
    | succ n ih =>
        rw [pow_succ']
        exact mul_nonneg ht (shifted_nonneg hw ih P)
  exact mul_nonneg (by positivity) (pw n P)

theorem evolve_nonneg (hw : Prob w) {F : Partition V → ℝ} (hF : ∀ P, 0 ≤ F P) {t : ℝ} (ht : 0 ≤ t)
    (P : Partition V) : 0 ≤ evolve w t F P := by
  let _ : NormedAlgebra ℚ (Operator V) := NormedAlgebra.restrictScalars ℚ ℝ (Operator V)
  have e : t • genC w = t • shifted V w + algebraMap ℝ (Operator V) (-(t * Fintype.card V)) := by
    rw [shifted,smul_add,smul_smul,Algebra.algebraMap_eq_smul_one]
    simp only [neg_smul]
    rw [add_assoc,add_neg_cancel,add_zero]
  rw [evolve,e,NormedSpace.exp_add_of_commute ((Algebra.commutes _ _).symm),
    ← NormedSpace.algebraMap_exp_comm (𝕂 := ℝ),← Real.exp_eq_exp_ℝ,Algebra.algebraMap_eq_smul_one,
    mul_smul_comm,mul_one]
  exact mul_nonneg (Real.exp_pos _).le (shifted_exp hw hF ht P)

end positive

/-- Law of the ancestral partition at time `t`. -/
def flow (w : Partition V → ℝ) (t : ℝ) (R : Partition V) : ℝ := evolve w t (atom R) whole

theorem atom_comm {X : Type} (a x : X) : atom a x = atom x a := by
  by_cases h : x = a
  · rw [h]
  · rw [atom_off h,atom_off (Ne.symm h)]

/-- Transition probabilities from a general starting partition. -/
def trans (w : Partition V → ℝ) (t : ℝ) (P R : Partition V) : ℝ := evolve w t (atom R) P

theorem evolve_sum (w : Partition V → ℝ) (t : ℝ) (F : Partition V → ℝ) (P : Partition V) :
    evolve w t F P = ∑ R, trans w t P R * F R := by
  have e : F = ∑ R, F R • atom R := by
    funext Q
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul]
    have := atom_expect Q F
    simp only [atom_comm Q,mul_comm (atom _ _)] at this
    exact this.symm
  conv_lhs => rw [e]
  rw [map_sum,Finset.sum_apply]
  refine sum_congr rfl fun R _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,trans,mul_comm]

theorem prob_trans (hw : Prob w) {t : ℝ} (ht : 0 ≤ t) (P : Partition V) : Prob (trans w t P) := by
  constructor
  · exact fun R => evolve_nonneg hw (fun Q => (prob_atom R).nn Q) ht P
  · have h := evolve_sum w t (fun _ => 1) P
    simp only [mul_one] at h
    rw [← h,evolve_eigen (gen_one hw)]
    simp

theorem prob_flow (hw : Prob w) {t : ℝ} (ht : 0 ≤ t) : Prob (flow w t) := prob_trans hw ht whole

/-- A set stays together with probability `exp (-t (1 - b_A))`. -/
theorem joined_flow (hw : Prob w) (t : ℝ) {A : Finset V} (hA : A.Nonempty) :
    joined (flow w t) A = Real.exp (-(t * (1 - joined w A))) := by
  have h := evolve_sum w t (fun P => inside P A) whole
  change evolve w t _ whole = joined (flow w t) A at h
  rw [← h,evolve_eigen (gen_inside hw hA),inside_whole,mul_one,mul_neg]

/-- The profile at time `t`. -/
def flowProfile (w : Partition V → ℝ) (t : ℝ) : ℝ :=
  timeProfile fun A => Real.exp (-(t * (1 - joined w A)))

theorem coef_flow (hw : Prob w) {t : ℝ} (ht : 0 ≤ t) : coef (flow w t) univ = flowProfile w t := by
  rw [coef_profile (prob_flow hw ht)]
  exact profile_congr fun A hA => joined_flow hw t (card_pos.mp (by omega))

end Recomb
#print axioms Recomb.prod_refineAt
#print axioms Recomb.gen_inside
#print axioms Recomb.evolve_backward
#print axioms Recomb.evolve_eigen
#print axioms Recomb.evolve_nonneg
#print axioms Recomb.prob_flow
#print axioms Recomb.joined_flow
#print axioms Recomb.coef_flow
