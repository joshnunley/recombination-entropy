import Rates
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

/-! All changes of the maximizing sets. For rational partition probabilities
the candidates are rational polynomials in an exponential, so the changes in
continuous time occur at finitely many logarithms of algebraic numbers. In
discrete time the largest remaining base decides every comparison after an
explicit test succeeds once. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {w : Partition V → ℝ}

/-- The candidates at time `t`. -/
def flowAlt (w : Partition V → ℝ) (t : ℝ) (S : Finset V) : ℝ :=
  altPrice (fun A => exp (-(t * (1 - joined w A)))) S

/-- The weight of `A` in the candidate of `S`. -/
def altWeight (S A : Finset V) : ℝ := if A ⊆ S then sign A / (S.card - 1) else 0

theorem alt_weights (z : Finset V → ℝ) (S : Finset V) :
    altPrice z S = ∑ A, altWeight S A * z A := by
  unfold altPrice altWeight
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,sum_div]
  have e : S.powerset = univ.filter fun A => A ⊆ S := by ext; simp
  rw [e]
  exact sum_congr rfl fun A _ => by ring

theorem weight_small (S : Finset V) {A : Finset V} (h : ¬ 2 ≤ A.card) : altWeight S A = 0 := by
  unfold altWeight
  rw [sign,if_neg h,zero_div,ite_self]

/-- Partition probabilities are rational. -/
def RationalLaw (w : Partition V → ℝ) : Prop := ∀ P, ∃ q : ℚ, w P = q

theorem joined_rational (h : RationalLaw w) (A : Finset V) : ∃ q : ℚ, joined w A = q := by
  choose q hq using h
  refine ⟨∑ P, q P * ∑ B ∈ P.parts, if A ⊆ B then 1 else 0,?_⟩
  have e (B : Finset V) : ((if A ⊆ B then 1 else 0 : ℚ) : ℝ) = if A ⊆ B then 1 else 0 := by
    split_ifs <;> norm_num
  unfold joined inside
  simp only [Rat.cast_sum,Rat.cast_mul,hq,e]

/-- A common denominator of the separation probabilities. -/
theorem common_denominator (hw : Prob w) (h : RationalLaw w) :
    ∃ M : ℕ, 0 < M ∧ ∃ k : Finset V → ℕ, ∀ A : Finset V, 2 ≤ A.card →
      1 - joined w A = k A / M := by
  choose q hq using joined_rational h
  let r (A : Finset V) : ℚ := 1 - q A
  refine ⟨∏ A, (r A).den,prod_pos fun A _ => (r A).den_pos,
    fun A => (r A).num.toNat * ∏ B ∈ univ.erase A, (r B).den,fun A hA => ?_⟩
  have e : 1 - joined w A = ((r A : ℚ) : ℝ) := by
    simp only [r]
    rw [hq A]
    push_cast
    ring
  have nn : 0 ≤ r A := by
    have : (0 : ℝ) ≤ ((r A : ℚ) : ℝ) := by
      rw [← e]
      linarith [(joined_bounds hw (card_pos.mp (by omega : 0 < A.card))).2]
    exact_mod_cast this
  have num : (((r A).num.toNat : ℕ) : ℝ) = (r A).num := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.mpr nn)
    exact_mod_cast this
  have d : ((r A).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r A).den_pos.ne'
  have o : ((∏ B ∈ univ.erase A, (r B).den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prod_pos fun B _ => (r B).den_pos).ne'
  rw [e,← mul_prod_erase univ (fun B => (r B).den) (mem_univ A),Nat.cast_mul,Nat.cast_mul,num,
    mul_div_mul_right _ _ o,Rat.cast_def]

/-- Every candidate is one rational polynomial in `exp (-t/M)`. -/
theorem flow_polynomials (hw : Prob w) (h : RationalLaw w) :
    ∃ M : ℕ, 0 < M ∧ ∃ q : Finset V → Polynomial ℚ, ∀ t S,
      flowAlt w t S = Polynomial.aeval (exp (-t / M)) (q S) := by
  obtain ⟨M,pos,k,hk⟩ := common_denominator hw h
  let c (S A : Finset V) : ℚ :=
    if A ⊆ S then (if 2 ≤ A.card then (-1) ^ A.card else 0) / ((S.card : ℚ) - 1) else 0
  have hc (S A : Finset V) : ((c S A : ℚ) : ℝ) = altWeight S A := by
    simp only [c,altWeight,sign]
    split_ifs <;> push_cast <;> rfl
  refine ⟨M,pos,fun S => ∑ A, Polynomial.C (c S A) * Polynomial.X ^ k A,fun t S => ?_⟩
  rw [flowAlt,alt_weights,map_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,eq_ratCast,hc]
  by_cases hA : 2 ≤ A.card
  · rw [← exp_nat_mul,hk A hA]
    congr 2
    ring
  · rw [weight_small S hA,zero_mul,zero_mul]

theorem sign_constant {f : ℝ → ℝ} (hf : Continuous f) {s t : ℝ} (st : s ≤ t)
    (no : ∀ x, s ≤ x → x ≤ t → f x ≠ 0) : f s < 0 ↔ f t < 0 := by
  constructor
  · intro a
    by_contra b
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc st hf.continuousOn ⟨a.le,not_lt.mp b⟩
    exact no x hx.1 hx.2 e
  · intro a
    by_contra b
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc' st hf.continuousOn ⟨a.le,not_lt.mp b⟩
    exact no x hx.1 hx.2 e

/-- Finitely many breakpoints, each a multiple of the logarithm of an algebraic
number. Between them every comparison of two candidates is constant. -/
theorem flow_changes (hw : Prob w) (h : RationalLaw w) :
    ∃ M : ℕ, 0 < M ∧ ∃ F : Finset ℝ,
      (∀ s ∈ F, 0 < s ∧ ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ IsAlgebraic ℚ ξ ∧ s = -(M * log ξ)) ∧
      ∀ s t : ℝ, 0 < s → s ≤ t → (∀ x ∈ F, ¬ (s ≤ x ∧ x ≤ t)) → ∀ S S' : Finset V,
        (flowAlt w s S < flowAlt w s S' ↔ flowAlt w t S < flowAlt w t S') := by
  classical
  obtain ⟨M,pos,q,hq⟩ := flow_polynomials hw h
  have pos' : (0 : ℝ) < M := Nat.cast_pos.mpr pos
  let R (x : Finset V × Finset V) : Finset ℝ :=
    ((q x.1 - q x.2).aroots ℝ).toFinset.filter fun ξ => 0 < ξ ∧ ξ < 1
  refine ⟨M,pos,(univ.biUnion R).image fun ξ => -(M * log ξ),?_,?_⟩
  · intro s hs
    obtain ⟨ξ,hξ,rfl⟩ := mem_image.mp hs
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hξ
    obtain ⟨root,lo,hi⟩ := mem_filter.mp hx
    have r := Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp root)
    refine ⟨?_,ξ,lo,hi,⟨_,r.1,r.2⟩,rfl⟩
    have := log_neg lo hi
    nlinarith
  · intro s t hs st clear S S'
    by_cases same : q S = q S'
    · have e (t : ℝ) : flowAlt w t S = flowAlt w t S' := by rw [hq,hq,same]
      rw [e,e]
      simp
    · have cont : Continuous fun t => flowAlt w t S - flowAlt w t S' := by
        simp only [hq]
        exact ((Polynomial.continuous_aeval _).comp (by fun_prop)).sub
          ((Polynomial.continuous_aeval _).comp (by fun_prop))
      have k := sign_constant cont st fun x lo hi z => ?_
      · simpa only [sub_neg] using k
      · refine clear x (mem_image.mpr ⟨exp (-x / M),mem_biUnion.mpr ⟨(S,S'),mem_univ _,
          mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
            ⟨sub_ne_zero.mpr same,?_⟩),exp_pos _,?_⟩⟩,?_⟩) ⟨lo,hi⟩
        · rw [map_sub,← hq,← hq]
          exact z
        · refine exp_lt_one_iff.mpr (div_neg_of_neg_of_pos ?_ pos')
          linarith
        · rw [log_exp]
          field_simp

/-- The same sets are maximizing at all times between two breakpoints. -/
theorem flow_maximizers {s t : ℝ} (h : ∀ S S' : Finset V,
      (flowAlt w s S < flowAlt w s S' ↔ flowAlt w t S < flowAlt w t S')) (S : Finset V) :
    (∀ S' : Finset V, 2 ≤ S'.card → flowAlt w s S' ≤ flowAlt w s S) ↔
      ∀ S' : Finset V, 2 ≤ S'.card → flowAlt w t S' ≤ flowAlt w t S := by
  refine forall_congr' fun S' => forall_congr' fun _ => ?_
  rw [← not_lt,← not_lt,h S S']

section dominance
variable (B : Finset ℝ) (c : ℝ → ℝ) (β : ℝ)

/-- The term of the base `β` exceeds all other terms together. -/
def Dominates (m : ℕ) : Prop := ∑ b ∈ B.erase β, |c b| * b ^ m < |c β| * β ^ m

variable {B c β}

/-- The test stays true once it holds. -/
theorem Dominates.later (pos : ∀ b ∈ B, 0 < b) (hβ : β ∈ B) (top : ∀ b ∈ B, b ≤ β) {m n : ℕ}
    (h : Dominates B c β m) (mn : m ≤ n) : Dominates B c β n := by
  induction n, mn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
      unfold Dominates at *
      calc
        _ ≤ ∑ b ∈ B.erase β, |c b| * b ^ n * β := sum_le_sum fun b hb => by
          have m := (mem_erase.mp hb).2
          rw [pow_succ,← mul_assoc]
          exact mul_le_mul_of_nonneg_left (top b m)
            (mul_nonneg (abs_nonneg _) (pow_nonneg (pos b m).le _))
        _ < |c β| * β ^ n * β := by
          rw [← sum_mul]
          exact mul_lt_mul_of_pos_right ih (pos β hβ)
        _ = _ := by rw [pow_succ,mul_assoc]

/-- The test succeeds in some generation. -/
theorem dominates_eventually (pos : ∀ b ∈ B, 0 < b) (hβ : β ∈ B) (top : ∀ b ∈ B, b ≤ β)
    (ne : c β ≠ 0) : ∃ m, 1 ≤ m ∧ Dominates B c β m := by
  have bp := pos β hβ
  have lim : Filter.Tendsto (fun m : ℕ => ∑ b ∈ B.erase β, |c b| * (b / β) ^ m) Filter.atTop
      (nhds 0) := by
    have each (b : ℝ) (hb : b ∈ B.erase β) :
        Filter.Tendsto (fun m : ℕ => |c b| * (b / β) ^ m) Filter.atTop (nhds 0) := by
      obtain ⟨ne,m⟩ := mem_erase.mp hb
      have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (pos b m).le bp.le)
        ((div_lt_one bp).mpr (lt_of_le_of_ne (top b m) ne))
      simpa using t.const_mul |c b|
    simpa using tendsto_finsetSum _ each
  obtain ⟨m,h1,h2⟩ := ((lim.eventually_lt_const (abs_pos.mpr ne)).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨m,h2,?_⟩
  have p : 0 < β ^ m := pow_pos bp m
  have := mul_lt_mul_of_pos_right h1 p
  rw [sum_mul] at this
  unfold Dominates
  refine lt_of_eq_of_lt (sum_congr rfl fun b _ => ?_) this
  rw [div_pow]
  field_simp

/-- The dominating term has the sign of the whole sum. -/
theorem Dominates.sign (hβ : β ∈ B) (bp : 0 < β) {m : ℕ} (pos : ∀ b ∈ B, 0 < b)
    (h : Dominates B c β m) :
    (0 < ∑ b ∈ B, c b * b ^ m ↔ 0 < c β) ∧ (∑ b ∈ B, c b * b ^ m < 0 ↔ c β < 0) := by
  have p : 0 < β ^ m := pow_pos bp m
  have r : |∑ b ∈ B.erase β, c b * b ^ m| < |c β| * β ^ m := by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_eq_of_lt (sum_congr rfl fun b hb => ?_) h)
    rw [abs_mul,abs_of_pos (pow_pos (pos b (mem_erase.mp hb).2) m)]
  rw [← add_sum_erase B _ hβ]
  obtain ⟨lo,hi⟩ := abs_lt.mp r
  rcases lt_trichotomy (c β) 0 with s | s | s
  · rw [abs_of_neg s] at lo hi
    exact ⟨iff_of_false (by linarith) (by linarith),iff_of_true (by linarith) s⟩
  · rw [s,abs_zero,zero_mul] at r
    exact absurd r (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos s] at lo hi
    exact ⟨iff_of_true (by linarith) s,iff_of_false (by linarith) (by linarith)⟩

end dominance

/-- The candidates in generation `m`. -/
def discreteAlt (w : Partition V → ℝ) (m : ℕ) (S : Finset V) : ℝ :=
  altPrice (fun A => joined w A ^ m) S

/-- The positive bases. -/
def bases (w : Partition V → ℝ) : Finset ℝ :=
  ((univ.filter fun A : Finset V => 2 ≤ A.card).image (joined w)).filter fun b => 0 < b

/-- Total weight of one base in the difference of two candidates. -/
def baseWeight (w : Partition V → ℝ) (S S' : Finset V) (b : ℝ) : ℝ :=
  ∑ A : Finset V with 2 ≤ A.card ∧ joined w A = b, (altWeight S A - altWeight S' A)

theorem discrete_grouped (hw : Prob w) (S S' : Finset V) {m : ℕ} (hm : 1 ≤ m) :
    discreteAlt w m S - discreteAlt w m S' = ∑ b ∈ bases w, baseWeight w S S' b * b ^ m := by
  classical
  let I := univ.filter fun A : Finset V => 2 ≤ A.card
  have a : discreteAlt w m S - discreteAlt w m S' =
      ∑ A ∈ I, (altWeight S A - altWeight S' A) * joined w A ^ m := by
    rw [discreteAlt,discreteAlt,alt_weights,alt_weights,← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun A _ => ?_
    split_ifs with c
    · ring
    · rw [weight_small S c,weight_small S' c]
      ring
  have b : ∑ A ∈ I, (altWeight S A - altWeight S' A) * joined w A ^ m =
      ∑ b ∈ I.image (joined w), baseWeight w S S' b * b ^ m := by
    rw [← sum_fiberwise_of_maps_to (g := joined w) (t := I.image (joined w))
      fun A hA => mem_image_of_mem _ hA]
    refine sum_congr rfl fun b _ => ?_
    rw [baseWeight,sum_mul]
    have e : I.filter (fun A => joined w A = b) =
        univ.filter fun A : Finset V => 2 ≤ A.card ∧ joined w A = b := by
      ext A
      simp [I]
    rw [e]
    exact sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2.2]
  rw [a,b,bases,sum_filter]
  refine sum_congr rfl fun b hb => ?_
  split_ifs with c
  · rfl
  · obtain ⟨A,hA,rfl⟩ := mem_image.mp hb
    have nn := (joined_bounds hw (card_pos.mp (by
      have := (mem_filter.mp hA).2
      omega : 0 < A.card))).1
    rw [le_antisymm (not_lt.mp c) nn,zero_pow (by omega),mul_zero]

/-- For positive generations two candidates either agree always, or a single
base passes the test in some generation and decides the order from then on. -/
theorem discrete_order (hw : Prob w) (S S' : Finset V) :
    (∀ m, 1 ≤ m → discreteAlt w m S = discreteAlt w m S') ∨
    ∃ β ∈ bases w, baseWeight w S S' β ≠ 0 ∧ ∃ m, 1 ≤ m ∧
      Dominates ((bases w).filter fun b => baseWeight w S S' b ≠ 0) (baseWeight w S S') β m ∧
      ∀ n, m ≤ n → (discreteAlt w n S' < discreteAlt w n S ↔ 0 < baseWeight w S S' β) ∧
        (discreteAlt w n S < discreteAlt w n S' ↔ baseWeight w S S' β < 0) := by
  classical
  let B := (bases w).filter fun b => baseWeight w S S' b ≠ 0
  have g {m : ℕ} (hm : 1 ≤ m) : discreteAlt w m S - discreteAlt w m S' =
      ∑ b ∈ B, baseWeight w S S' b * b ^ m := by
    rw [discrete_grouped hw S S' hm,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with c
    · rfl
    · rw [not_not.mp c,zero_mul]
  by_cases ne : B.Nonempty
  · right
    obtain ⟨β,hβ,top⟩ := exists_max_image B id ne
    have pos : ∀ b ∈ B, 0 < b := fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
    have weight := (mem_filter.mp hβ).2
    obtain ⟨m,hm,dom⟩ := dominates_eventually pos hβ top weight
    refine ⟨β,(mem_filter.mp hβ).1,weight,m,hm,dom,fun n hn => ?_⟩
    have s := (dom.later pos hβ top hn).sign hβ (pos β hβ) pos
    rw [← g (hm.trans hn),sub_pos,sub_neg] at s
    exact s
  · left
    intro m hm
    have := g hm
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty] at this
    linarith

/-- The maximizing sets are the same in all late generations. -/
theorem discrete_stable (hw : Prob w) : ∃ m, 1 ≤ m ∧ ∀ n, m ≤ n → ∀ S S' : Finset V,
    (discreteAlt w n S < discreteAlt w n S' ↔ discreteAlt w m S < discreteAlt w m S') := by
  have each (x : Finset V × Finset V) : ∃ m, 1 ≤ m ∧ ∃ s : Prop, ∀ n, m ≤ n →
      (discreteAlt w n x.1 < discreteAlt w n x.2 ↔ s) := by
    rcases discrete_order hw x.1 x.2 with h | ⟨β,_,_,m,hm,_,h⟩
    · exact ⟨1,le_rfl,False,fun n hn => by simp [h n hn]⟩
    · exact ⟨m,hm,_,fun n hn => (h n hn).2⟩
  choose m hm s h using each
  refine ⟨univ.sup m + 1,by omega,fun n hn S S' => ?_⟩
  have b : m (S,S') ≤ univ.sup m := le_sup (mem_univ _)
  exact (h (S,S') n (by omega)).trans (h (S,S') _ (by omega)).symm

end Recomb
#print axioms Recomb.flow_polynomials
#print axioms Recomb.flow_changes
#print axioms Recomb.flow_maximizers
#print axioms Recomb.dominates_eventually
#print axioms Recomb.discrete_order
#print axioms Recomb.discrete_stable
