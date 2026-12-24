import States
import Rates

/-! Theorem 5 for density matrices. The ancestral partitions are those of the
classical equation. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Recomb.Quantum
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (Y i)] {r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ} {w : Partition V → ℝ}

theorem choices (hw : Prob w) (T : Finset (Finset V)) (g : Finset V → Partition V → ℂ) :
    ∑ c : Finset V → Partition V, (∏ B, (w (c B) : ℂ)) * ∏ B ∈ T, g B (c B) =
      ∏ B ∈ T, ∑ C, (w C : ℂ) * g B C := by
  have e (c : Finset V → Partition V) : (∏ B, (w (c B) : ℂ)) * ∏ B ∈ T, g B (c B) =
      ∏ B, (w (c B) : ℂ) * if B ∈ T then g B (c B) else 1 := by
    rw [prod_mul_distrib,Fintype.prod_ite_mem]
  simp only [e]
  rw [← Fintype.prod_sum fun B C => (w C : ℂ) * if B ∈ T then g B C else 1]
  have f (B : Finset V) : ∑ C, (w C : ℂ) * (if B ∈ T then g B C else 1) =
      if B ∈ T then ∑ C, (w C : ℂ) * g B C else 1 := by
    split_ifs
    · rfl
    · simp only [mul_one]
      rw [← Complex.ofReal_sum,hw.sum,Complex.ofReal_one]
  simp only [f]
  rw [Fintype.prod_ite_mem]

theorem composed (u w : Partition V → ℝ) (F : Partition V → ℂ) :
    ∑ R, (comp u w R : ℂ) * F R =
      ∑ P, (u P : ℂ) * ∑ c : Finset V → Partition V, (∏ B, (w (c B) : ℂ)) * F (refine P c) := by
  have e (R : Partition V) : (comp u w R : ℂ) = ∑ P, ∑ c : Finset V → Partition V,
      if refine P c = R then (u P : ℂ) * ∏ B, (w (c B) : ℂ) else 0 := by
    unfold comp
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun P _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun c _ => ?_
    split_ifs
    · push_cast
      rfl
    · exact Complex.ofReal_zero
  simp only [e,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq univ (refine P c),if_pos (mem_univ _)]
  ring

theorem recomb_entry (w : Partition V → ℝ) (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (x y : ∀ i, Y i) :
    recombState w r x y = ∑ P, (w P : ℂ) * ∏ B ∈ P.parts, entry r B x y := by
  rw [← entry_univ (recombState w r),entry_mix]
  simp only [univ_inter]

theorem state_comp (u : Partition V → ℝ) (hw : Prob w) (h : State r) :
    recombState (comp u w) r = recombState u (recombState w r) := by
  ext x y
  rw [recomb_entry,recomb_entry,composed u w fun R => ∏ B ∈ R.parts, entry r B x y]
  refine sum_congr rfl fun P _ => congrArg ((u P : ℂ) * ·) ?_
  simp only [prod_refine P _ (fun X => entry r X x y) ((entry_empty r x y).trans h.unit)]
  rw [choices hw P.parts fun B C => ∏ D ∈ C.parts, entry r (D ∩ B) x y]
  refine prod_congr rfl fun B _ => ?_
  rw [entry_mix]
  simp only [inter_comm B]

variable [Nonempty V]

theorem state_generation (hw : Prob w) (h : State r) (m : ℕ) :
    (recombState w)^[m] r = recombState (generation w m) r := by
  induction m generalizing r with
  | zero =>
      ext x y
      rw [Function.iterate_zero_apply,recomb_entry,generation,sum_eq_single whole]
      · rw [atom_self,whole_parts,prod_singleton,entry_univ,Complex.ofReal_one,one_mul]
      · intro R _ ne
        rw [atom_off ne,Complex.ofReal_zero,zero_mul]
      · simp
  | succ m ih =>
      rw [Function.iterate_succ_apply,ih (state_recomb hw h),generation,state_comp _ hw h]

/-- Equation (9) for density matrices in discrete time. -/
theorem state_discrete [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) (m : ℕ) :
    IsLUB {q | ∃ r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ, State r ∧ 0 < totalCorrelation r ∧
      totalCorrelation ((recombState w)^[m] r) / totalCorrelation r = q} (discreteProfile w m) := by
  have s := (state_supremum (Y := Y) hV (prob_generation hw m)).1
  rw [coef_generation hw] at s
  convert s using 3 with q
  constructor
  · rintro ⟨r,h,pos,rfl⟩
    exact ⟨r,h,pos,by rw [state_generation hw h]⟩
  · rintro ⟨r,h,pos,rfl⟩
    exact ⟨r,h,pos,by rw [state_generation hw h]⟩

/-- Solutions of the equation for density matrices on the half-line. -/
structure StateSolves (w : Partition V → ℝ) (r : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ) : Prop where
  start : State (r 0)
  equation (t : ℝ) (ht : 0 ≤ t) (x y : ∀ i, Y i) :
    HasDerivWithinAt (fun t => r t x y) (recombState w (r t) x y - r t x y) (Set.Ici 0) t

theorem flow_entry (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (t : ℝ) (S : Finset V) (x y : ∀ i, Y i) :
    entry (recombState (flow w t) r) S x y =
      branch w (fun D => entry r D x y) t whole S := by
  rw [entry_mix]
  unfold branch
  refine sum_congr rfl fun R _ => ?_
  rw [Complex.real_smul]
  simp only [inter_comm S]
  rfl

theorem state_zero (w : Partition V → ℝ) (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) :
    recombState (flow w 0) r = r := by
  ext x y
  rw [← entry_univ (recombState (flow w 0) r),flow_entry,branch_zero,whole_parts,prod_singleton,
    univ_inter,entry_univ]

theorem state_flow (hw : Prob w) (h : State r) :
    StateSolves w fun t => recombState (flow w t) r where
  start := by rwa [state_zero w r]
  equation t ht x y := by
    let a (D : Finset V) : ℂ := entry r D x y
    have one : a ∅ = 1 := (entry_empty r x y).trans h.unit
    have e (s : ℝ) : recombState (flow w s) r x y = branch w a s whole univ := by
      rw [← entry_univ (recombState (flow w s) r),flow_entry]
    have d := whole_deriv w a t univ
    have f : (∑ C, w C • branch w a t C univ - branch w a t whole univ) =
        recombState w (recombState (flow w t) r) x y - recombState (flow w t) r x y := by
      rw [e,recomb_entry w]
      congr 1
      refine sum_congr rfl fun C _ => ?_
      rw [Complex.real_smul,branching hw one ht]
      refine congrArg ((w C : ℂ) * ·) (prod_congr rfl fun D _ => ?_)
      rw [inter_univ,flow_entry]
    rw [f] at d
    exact (d.congr_of_eventuallyEq (Filter.Eventually.of_forall e)).hasDerivWithinAt

/-- The vector field on entries. -/
def field (w : Partition V → ℝ) (p : (∀ i, Y i) → (∀ i, Y i) → ℂ) : (∀ i, Y i) → (∀ i, Y i) → ℂ :=
  fun x y => recombState w (Matrix.of p) x y - p x y

theorem state_smooth (w : Partition V → ℝ) : ContDiff ℝ 1 (field (Y := Y) w) := by
  refine contDiff_pi.mpr fun x => contDiff_pi.mpr fun y => ?_
  have c (x y : ∀ i, Y i) : ContDiff ℝ 1 fun p : (∀ i, Y i) → (∀ i, Y i) → ℂ => p x y :=
    contDiff_apply_apply ℝ ℂ x y
  unfold field
  simp only [recomb_entry]
  refine ContDiff.sub (ContDiff.sum fun P _ => contDiff_const.mul (contDiff_prod fun B _ => ?_)) (c x y)
  unfold entry reduced
  exact ContDiff.sum fun z _ => c _ _

theorem state_unique {p q : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (hp : StateSolves w p)
    (hq : StateSolves w q) (start : p 0 = q 0) {t : ℝ} (ht : 0 ≤ t) : p t = q t := by
  let E := (∀ i, Y i) → (∀ i, Y i) → ℂ
  let f (p : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (t : ℝ) : E := fun x y => p t x y
  have whole {p : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (hp : StateSolves w p) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (f p) (field w (f p s)) (Set.Ici 0) s :=
    hasDerivWithinAt_pi.mpr fun x => hasDerivWithinAt_pi.mpr fun y => hp.equation s hs x y
  have cont {p : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (hp : StateSolves w p) :
      ContinuousOn (f p) (Set.Icc 0 t) := fun s hs =>
    ((whole hp s hs.1).mono Set.Icc_subset_Ici_self).continuousWithinAt
  have der {p : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (hp : StateSolves w p) : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (f p) (field w (f p s)) (Set.Ici s) s := fun s hs =>
    (whole hp s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn (cont hp)
  obtain ⟨N,hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn (cont hq)
  obtain ⟨K,hK⟩ := (state_smooth (Y := Y) w).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) (max M N)) (isCompact_closedBall 0 (max M N))
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ p => field w p)
    (s := fun _ => Metric.closedBall (0 : E) (max M N))
    (fun _ _ => hK) (cont hp) (der hp)
    (fun s hs => mem_closedBall_zero_iff.mpr
      ((hM s (Set.Ico_subset_Icc_self hs)).trans (le_max_left _ _)))
    (cont hq) (der hq)
    (fun s hs => mem_closedBall_zero_iff.mpr
      ((hN s (Set.Ico_subset_Icc_self hs)).trans (le_max_right _ _)))
    (funext fun x => funext fun y => congrFun (congrFun start x) y) (Set.right_mem_Icc.mpr ht)
  ext x y
  exact congrFun (congrFun h x) y

/-- The representation by the ancestral partition. -/
theorem state_rep (hw : Prob w) {p : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (hp : StateSolves w p)
    {t : ℝ} (ht : 0 ≤ t) : p t = recombState (flow w t) (p 0) :=
  state_unique hp (state_flow hw hp.start) (state_zero w (p 0)).symm ht

theorem state_prob (hw : Prob w) {p : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (hp : StateSolves w p)
    {t : ℝ} (ht : 0 ≤ t) : State (p t) := by
  rw [state_rep hw hp ht]
  exact state_recomb (prob_flow hw ht) hp.start

/-- Equation (9) for density matrices in continuous time. -/
theorem state_continuous [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) {t : ℝ}
    (ht : 0 ≤ t) : IsLUB {q | ∃ r : ℝ → Matrix (∀ i, Y i) (∀ i, Y i) ℂ, StateSolves w r ∧
      0 < totalCorrelation (r 0) ∧ totalCorrelation (r t) / totalCorrelation (r 0) = q}
      (flowProfile w t) := by
  have s := (state_supremum (Y := Y) hV (prob_flow hw ht)).1
  rw [coef_flow hw ht] at s
  convert s using 3 with q
  constructor
  · rintro ⟨r,h,pos,rfl⟩
    exact ⟨r 0,h.start,pos,by rw [state_rep hw h ht]⟩
  · rintro ⟨r,h,pos,rfl⟩
    exact ⟨_,state_flow hw h,by rwa [state_zero w r],by rw [state_zero w r]⟩

end Recomb.Quantum
#print axioms Recomb.Quantum.state_comp
#print axioms Recomb.Quantum.state_generation
#print axioms Recomb.Quantum.state_discrete
#print axioms Recomb.Quantum.state_flow
#print axioms Recomb.Quantum.state_unique
#print axioms Recomb.Quantum.state_continuous
