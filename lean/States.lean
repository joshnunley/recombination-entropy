import Additive
import Generations

/-! Density matrices on finitely many sites. The quantum total correlation
contracts by the same exact coefficient, and diagonal states attain it. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Recomb.Quantum
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (Y i)] {r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ} {w : Partition V → ℝ}

/-- Density matrices. -/
structure State {n : Type} [Fintype n] (r : Matrix n n ℂ) : Prop where
  pos : r.PosSemidef
  unit : trace r = 1

theorem State.some {n : Type} [Fintype n] {r : Matrix n n ℂ} (h : State r) : Nonempty n := by
  by_contra no
  rw [not_nonempty_iff] at no
  have u := h.unit
  simp [Matrix.trace] at u

/-- Sum of the one-site entropies minus the joint entropy. This is the relative
entropy to the product of the one-site states. -/
def totalCorrelation (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) : ℝ := ∑ i, vN (reduced r {i}) - vN r

/-- Entropy of a set of sites. -/
def entropyOn (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (S : Finset V) : ℝ := vN (reduced r S)

theorem entropy_full (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) : entropyOn r univ = vN r := by
  let e : (∀ i, Y i) ≃ Part Y (univ : Finset V) :=
    { toFun := fun x i => x i
      invFun := fun x i => x ⟨i,mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [entropyOn,← vN_sub e]
  congr 1
  ext x y
  exact entry_univ r x y

theorem entropy_empty (h : State r) : entropyOn r ∅ = 0 := by
  have one : reduced r ∅ = diagonal fun _ => ((1 : ℝ) : ℂ) := by
    have := h.some
    obtain ⟨d⟩ := this
    ext x y
    have e (z : Part Y (∅ : Finset V)) : z = fun i : {i // i ∈ (∅ : Finset V)} => d i :=
      funext fun i => absurd i.2 (notMem_empty _)
    rw [e x,e y,diagonal_apply_eq,Complex.ofReal_one,← h.unit]
    exact entry_empty r d d
  rw [entropyOn,one,vN_diagonal]
  simp

/-- Strong subadditivity for sets of sites. -/
theorem entropy_sub (h : State r) : Submod (entropyOn r) := by
  obtain ⟨d⟩ := h.some
  have ne (i : V) : Nonempty (Y i) := ⟨d i⟩
  let R : Matrix ((∀ i, Y i) × Unit) ((∀ i, Y i) × Unit) ℂ := r.submatrix Prod.fst Prod.fst
  have s := quantum_sub (h.pos.submatrix _ : R.PosSemidef)
  have e (T : Finset V) : vN (red R T) = entropyOn r T :=
    vN_sub (Equiv.prodPUnit (Part Y T)) (reduced r T)
  have g : given R = entropyOn r := by
    funext T
    rw [given,e,e,entropy_empty h,sub_zero]
  rwa [g] at s

theorem total_eq (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) :
    totalCorrelation r = total (entropyOn r) := by
  rw [totalCorrelation,total,singles,entropy_full]
  rfl

theorem state_split (h : State r) (P : Partition V) : State (splitState P r) := by
  obtain ⟨d⟩ := h.some
  refine ⟨(split_spectral h.pos h.unit P).1,?_⟩
  rw [← entry_empty _ d d,entry_split]
  refine prod_eq_one fun B _ => ?_
  rw [empty_inter,entry_empty,h.unit]

theorem state_recomb (hw : Prob w) (h : State r) : State (recombState w r) := by
  refine ⟨mix_pos hw.nn fun P => (state_split h P).pos,?_⟩
  unfold recombState
  rw [trace_sum]
  simp only [trace_smul,(state_split h _).unit,smul_eq_mul,mul_one]
  rw [← Complex.ofReal_sum,hw.sum,Complex.ofReal_one]

/-- One-site states are preserved. -/
theorem recomb_reduced (hw : Prob w) (h : State r) (i : V) :
    reduced (recombState w r) {i} = reduced r {i} := by
  have := h.some
  refine reduced_ext fun x y => ?_
  rw [entry_mix]
  have e (P : Partition V) : ∏ B ∈ P.parts, entry r ({i} ∩ B) x y = entry r {i} x y := by
    rw [prod_eq_single_of_mem (P.part i) (P.part_mem.mpr (mem_univ i)),
      inter_eq_left.mpr (singleton_subset_iff.mpr (P.mem_part (mem_univ i)))]
    intro C hC ne
    have : ({i} : Finset V) ∩ C = ∅ := by
      rw [singleton_inter_of_notMem fun hi => ne (P.part_eq_of_mem hC hi).symm]
    rw [this,entry_empty,h.unit]
  simp only [e]
  rw [← sum_mul,← Complex.ofReal_sum,hw.sum,Complex.ofReal_one,one_mul]

/-- The quantum contraction. -/
theorem state_contract (hw : Prob w) (h : State r) :
    totalCorrelation (recombState w r) ≤ coef w univ * totalCorrelation r := by
  have s := static_comparison hw (entropy_sub h)
  have c : ∑ P, w P * vN (splitState P r) ≤ vN (recombState w r) :=
    vN_concave hw.nn hw.sum fun P => (state_split h P).pos
  have e : ∑ P, w P * blockLoss P (entropyOn r) = ∑ P, w P * vN (splitState P r) - vN r := by
    have l (P : Partition V) : w P * blockLoss P (entropyOn r) =
        w P * vN (splitState P r) - w P * vN r := by
      rw [blockLoss,(split_spectral h.pos h.unit P).2,entropy_full]
      exact mul_sub _ _ _
    simp only [l,sum_sub_distrib,← sum_mul,hw.sum,one_mul]
  rw [e,← total_eq] at s
  rw [totalCorrelation]
  simp only [recomb_reduced hw h]
  have t : totalCorrelation r = ∑ i, vN (reduced r {i}) - vN r := rfl
  linarith

section diagonal
variable {p : (∀ i, Y i) → ℝ}

/-- The diagonal state of a law. -/
def lawState (p : (∀ i, Y i) → ℝ) : Matrix (∀ i, Y i) (∀ i, Y i) ℂ := diagonal fun x => (p x : ℂ)

theorem state_law (hp : Prob p) : State (lawState p) := by
  refine ⟨PosSemidef.diagonal fun x => Complex.zero_le_real.mpr (hp.nn x),?_⟩
  rw [lawState,trace_diagonal,← Complex.ofReal_sum,hp.sum,Complex.ofReal_one]

theorem law_posDef (pos : ∀ x, 0 < p x) : (lawState p).PosDef :=
  PosDef.diagonal fun x => Complex.zero_lt_real.mpr (pos x)

theorem sum_glue (S : Finset V) (x : ∀ i, Y i) (f : (∀ i, Y i) → ℝ) :
    ∑ z : Rest Y S, f (glue S (fun i => x i) z) = ∑ u, if ∀ i ∈ S, x i = u i then f u else 0 := by
  refine Fintype.sum_of_injective (fun z => glue S (fun i => x i) z) (fun z z' h => ?_) _ _
    (fun u hu => if_neg fun g => hu ⟨fun i => u i,funext fun i => ?_⟩) fun z => ?_
  · funext i
    have := congrFun h i
    simpa only [glue_off S _ _ i.2] using this
  · by_cases h : i ∈ S
    · exact (glue_on S _ _ h).trans (g i h)
    · exact glue_off S _ _ h
  · refine (if_pos fun i h => ?_).symm
    exact (glue_on S (fun i => x i) z h).symm

/-- Partial traces of a diagonal state are diagonal, with the marginals as
entries. -/
theorem entry_law (S : Finset V) (x y : ∀ i, Y i) :
    entry (lawState p) S x y = if ∀ i ∈ S, x i = y i then (Recomb.marg p S x : ℂ) else 0 := by
  unfold entry reduced lawState
  split_ifs with h
  · have e : (fun i : {i // i ∈ S} => y i) = fun i : {i // i ∈ S} => x i :=
      funext fun i => (h i i.2).symm
    rw [e]
    simp only [diagonal_apply_eq]
    rw [← Complex.ofReal_sum,sum_glue]
    unfold Recomb.marg
    congr 1
    exact sum_congr rfl fun u _ => by congr
  · refine sum_eq_zero fun z _ => diagonal_apply_ne _ fun e => h fun i hi => ?_
    have := congrFun e i
    simpa only [glue_on S _ _ hi] using this

theorem split_law (P : Partition V) : splitState P (lawState p) = lawState (splitLaw P p) := by
  ext x y
  rw [split_entry]
  simp only [entry_law]
  unfold lawState
  by_cases h : x = y
  · subst y
    rw [diagonal_apply_eq,splitLaw,Complex.ofReal_prod]
    exact prod_congr rfl fun B _ => if_pos fun _ _ => rfl
  · rw [diagonal_apply_ne _ h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (P.part_mem.mpr (mem_univ i)) (if_neg fun g =>
      hi (g i (P.mem_part (mem_univ i))))

theorem recomb_law (w : Partition V → ℝ) :
    recombState w (lawState p) = lawState (recomb w p) := by
  unfold recombState
  simp only [split_law]
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,lawState]
  by_cases h : x = y
  · subst y
    simp only [diagonal_apply_eq,recomb]
    push_cast
    rfl
  · simp only [diagonal_apply_ne _ h,mul_zero,sum_const_zero]

theorem entropy_site (i : V) : vN (reduced (lawState p) {i}) = ent p {i} := by
  by_cases ne : Nonempty (∀ i, Y i)
  · obtain ⟨d⟩ := ne
    let e : Y i ≃ Part Y ({i} : Finset V) :=
      { toFun := fun a k => cast (congrArg Y (mem_singleton.mp k.2).symm) a
        invFun := fun x => x ⟨i,mem_singleton_self i⟩
        left_inv := fun a => rfl
        right_inv := fun x => by
          funext ⟨k,hk⟩
          have := mem_singleton.mp hk
          subst this
          rfl }
    have m : (reduced (lawState p) {i}).submatrix e e = diagonal fun a => (site p i a : ℂ) := by
      ext a b
      have x (a : Y i) : e a = fun k : {k // k ∈ ({i} : Finset V)} => Function.update d i a k := by
        funext ⟨k,hk⟩
        have := mem_singleton.mp hk
        subst this
        simp only [Function.update_self]
        rfl
      rw [submatrix_apply,x a,x b]
      change entry (lawState p) {i} _ _ = _
      rw [entry_law]
      simp only [mem_singleton,forall_eq,Function.update_self,marg_single]
      by_cases h : a = b
      · subst b
        rw [if_pos rfl,diagonal_apply_eq]
      · rw [if_neg h,diagonal_apply_ne _ h]
    rw [← vN_sub e,m,vN_diagonal,ent_single]
  · have em : IsEmpty (∀ i, Y i) := not_nonempty_iff.mp ne
    have z : reduced (lawState p) {i} = 0 := by
      ext x y
      refine sum_eq_zero fun u _ => em.elim (glue {i} x u)
    have v : vN (0 : Matrix (Part Y {i}) (Part Y {i}) ℂ) = 0 := by
      have d : (0 : Matrix (Part Y {i}) (Part Y {i}) ℂ) = diagonal fun _ => ((0 : ℝ) : ℂ) := by simp
      rw [d,vN_diagonal]
      simp
    rw [z,v,ent]
    simp

/-- Diagonal states have the classical total correlation. -/
theorem total_law (hp : Prob p) : totalCorrelation (lawState p) = TC p := by
  rw [totalCorrelation,tc_entropy hp]
  simp only [entropy_site]
  congr 1
  rw [lawState,vN_diagonal,ent]
  refine sum_congr rfl fun x _ => ?_
  rw [marg_univ,Real.negMulLog]
  ring

end diagonal

/-- Theorem 1 for density matrices, also with positive definite inputs. -/
theorem state_supremum [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) :
    IsLUB {q | ∃ r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ, State r ∧ 0 < totalCorrelation r ∧
      totalCorrelation (recombState w r) / totalCorrelation r = q} (coef w univ) ∧
    IsLUB {q | ∃ r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ, r.PosDef ∧ State r ∧ 0 < totalCorrelation r ∧
      totalCorrelation (recombState w r) / totalCorrelation r = q} (coef w univ) := by
  have up {r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (h : State r) (pos : 0 < totalCorrelation r) :
      totalCorrelation (recombState w r) / totalCorrelation r ≤ coef w univ :=
    (div_le_iff₀ pos).mpr (state_contract hw h)
  have low {b : ℝ} (hb : ∀ r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ, r.PosDef → State r →
      0 < totalCorrelation r → totalCorrelation (recombState w r) / totalCorrelation r ≤ b) :
      coef w univ ≤ b := by
    refine (positive_supremum (Y := Y) hV hw).2 ?_
    rintro _ ⟨p,pos,hp,tc,rfl⟩
    have h := hb (lawState p) (law_posDef pos) (state_law hp) (by rwa [total_law hp])
    rwa [recomb_law,total_law hp,total_law (prob_recomb hw hp)] at h
  refine ⟨⟨?_,fun b hb => low fun r _ h pos => hb ⟨r,h,pos,rfl⟩⟩,
    ⟨?_,fun b hb => low fun r d h pos => hb ⟨r,d,h,pos,rfl⟩⟩⟩
  · rintro _ ⟨r,h,pos,rfl⟩
    exact up h pos
  · rintro _ ⟨r,_,h,pos,rfl⟩
    exact up h pos

end Recomb.Quantum
#print axioms Recomb.Quantum.entropy_sub
#print axioms Recomb.Quantum.state_recomb
#print axioms Recomb.Quantum.recomb_reduced
#print axioms Recomb.Quantum.state_contract
#print axioms Recomb.Quantum.recomb_law
#print axioms Recomb.Quantum.total_law
#print axioms Recomb.Quantum.state_supremum
