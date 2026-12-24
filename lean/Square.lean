import Parents

/-! Four sites in a square. The two rows are copied with probability `3/5` and
the two columns otherwise. The best set changes from the whole square to a row,
in discrete and in continuous time. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb

abbrev Square := Bool × Bool

def rows : Partition Square := ofLabels Prod.fst
def columns : Partition Square := ofLabels Prod.snd

/-- The law of the example. -/
def squareLaw (P : Partition Square) : ℝ := 3 / 5 * atom rows P + 2 / 5 * atom columns P

theorem prob_square : Prob squareLaw := by
  constructor
  · intro P
    have a := (prob_atom rows).nn P
    have b := (prob_atom columns).nn P
    unfold squareLaw
    linarith
  · unfold squareLaw
    rw [sum_add_distrib,← mul_sum,← mul_sum,(prob_atom rows).sum,(prob_atom columns).sum]
    norm_num

theorem square_joined (A : Finset Square) :
    joined squareLaw A = 3 / 5 * inside rows A + 2 / 5 * inside columns A := by
  unfold joined squareLaw
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [atom_expect,atom_expect]

theorem meets_labels {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (x : V → J) (S : Finset V) : meets (ofLabels x) S = (S.image x).card := by
  rw [← occupied_rep]
  refine card_bij' (fun j _ => x j) (fun a h => rep (ofLabels x) (mem_image.mp h).choose) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have e : x (rep (ofLabels x) i) = x i := by
      rw [← ofLabels_part,(ofLabels x).part_eq_of_mem ((ofLabels x).part_mem.mpr (mem_univ i))
        (rep_mem _ i)]
    rw [e]
    exact mem_image_of_mem x hi
  · intro a h
    exact mem_image_of_mem _ (mem_image.mp h).choose_spec.1
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have e : x (rep (ofLabels x) i) = x i := by
      rw [← ofLabels_part,(ofLabels x).part_eq_of_mem ((ofLabels x).part_mem.mpr (mem_univ i))
        (rep_mem _ i)]
    generalize_proofs q
    rw [rep_eq,ofLabels_part,q.choose_spec.2,e]
  · intro a h
    generalize_proofs q
    have e : x (rep (ofLabels x) q.choose) = x q.choose := by
      rw [← ofLabels_part,(ofLabels x).part_eq_of_mem
        ((ofLabels x).part_mem.mpr (mem_univ q.choose)) (rep_mem _ _)]
    rw [e,q.choose_spec.2]

/-- A probability of staying together that takes one value on row pairs, one on
column pairs and one on all other sets. -/
def squareMix (r c o : ℝ) (A : Finset Square) : ℝ :=
  (r - o) * inside rows A + (c - o) * inside columns A + o

theorem square_alt (r c o : ℝ) {S : Finset Square} (hS : 2 ≤ S.card) :
    altPrice (squareMix r c o) S =
      ((r - o) * (S.card - (S.image Prod.fst).card) +
        (c - o) * (S.card - (S.image Prod.snd).card) + o * (S.card - 1)) / (S.card - 1) := by
  have a := alt S
  rw [if_pos (card_pos.mp (by omega : 0 < S.card))] at a
  have m1 := meets_labels (Prod.fst : Square → Bool) S
  have m2 := meets_labels (Prod.snd : Square → Bool) S
  rw [← m1,← m2]
  have h1 := inside_uses rows S
  have h2 := inside_uses columns S
  unfold altPrice squareMix
  congr 1
  change _ = (r - o) * ((S.card : ℝ) - meets rows S) + (c - o) * (S.card - meets columns S) + _
  rw [← h1,← h2,← a,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun A _ => by ring

/-- The possible shapes of a set with at least two sites. -/
theorem square_shapes (S : Finset Square) (hS : 2 ≤ S.card) :
    (S.card = 2 ∧ (S.image Prod.fst).card = 1 ∧ (S.image Prod.snd).card = 2) ∨
    (S.card = 2 ∧ (S.image Prod.fst).card = 2 ∧ (S.image Prod.snd).card = 1) ∨
    (S.card = 2 ∧ (S.image Prod.fst).card = 2 ∧ (S.image Prod.snd).card = 2) ∨
    (S.card = 3 ∧ (S.image Prod.fst).card = 2 ∧ (S.image Prod.snd).card = 2) ∨
    (S.card = 4 ∧ (S.image Prod.fst).card = 2 ∧ (S.image Prod.snd).card = 2) := by
  revert S
  decide

def rowPair : Finset Square := {(false,false),(false,true)}
def columnPair : Finset Square := {(false,false),(true,false)}
def diagonal : Finset Square := {(false,false),(true,true)}
def triple : Finset Square := {(false,false),(false,true),(true,false)}

theorem square_values (r c o : ℝ) :
    altPrice (squareMix r c o) rowPair = r ∧ altPrice (squareMix r c o) columnPair = c ∧
    altPrice (squareMix r c o) diagonal = o ∧
    altPrice (squareMix r c o) triple = (r + c) / 2 ∧
    altPrice (squareMix r c o) univ = (2 * r + 2 * c - o) / 3 := by
  have n1 : rowPair.card = 2 ∧ (rowPair.image Prod.fst).card = 1 ∧
    (rowPair.image Prod.snd).card = 2 := by decide
  have n2 : columnPair.card = 2 ∧ (columnPair.image Prod.fst).card = 2 ∧
    (columnPair.image Prod.snd).card = 1 := by decide
  have n3 : diagonal.card = 2 ∧ (diagonal.image Prod.fst).card = 2 ∧
    (diagonal.image Prod.snd).card = 2 := by decide
  have n4 : triple.card = 3 ∧ (triple.image Prod.fst).card = 2 ∧
    (triple.image Prod.snd).card = 2 := by decide
  have n5 : (univ : Finset Square).card = 4 ∧ ((univ : Finset Square).image Prod.fst).card = 2 ∧
    ((univ : Finset Square).image Prod.snd).card = 2 := by decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [square_alt r c o n1.1.ge,n1.1,n1.2.1,n1.2.2]
    norm_num
  · rw [square_alt r c o n2.1.ge,n2.1,n2.2.1,n2.2.2]
    norm_num
  · rw [square_alt r c o n3.1.ge,n3.1,n3.2.1,n3.2.2]
    norm_num
  · rw [square_alt r c o (by omega),n4.1,n4.2.1,n4.2.2]
    norm_num
    ring
  · rw [square_alt r c o (by omega),n5.1,n5.2.1,n5.2.2]
    norm_num
    ring

/-- Only a row and the whole square compete when `o ≤ c ≤ r`. -/
theorem square_profile {r c o : ℝ} (h1 : o ≤ c) (h2 : c ≤ r) :
    timeProfile (squareMix r c o) = max r ((2 * r + 2 * c - o) / 3) := by
  obtain ⟨v1,_,_,_,v5⟩ := square_values r c o
  refine le_antisymm (profile_le (by decide) fun S hS => ?_) (max_le ?_ ?_)
  · rw [square_alt r c o hS]
    rcases square_shapes S hS with h | h | h | h | h <;> rw [h.1,h.2.1,h.2.2]
    · refine le_max_of_le_left ?_
      norm_num
    · refine le_max_of_le_left ?_
      norm_num
      linarith
    · refine le_max_of_le_left ?_
      norm_num
      linarith
    · refine le_max_of_le_left ?_
      norm_num
      linarith
    · refine le_max_of_le_right ?_
      norm_num
      linarith
  · exact v1.symm.le.trans (alt_le (S := rowPair) (by decide))
  · exact v5.symm.le.trans (alt_le (S := univ) (by decide))

/-- A set of two or more sites lies in a row, in a column or in neither. -/
theorem square_mixes (g : ℝ → ℝ) {A : Finset Square} (hA : 2 ≤ A.card) :
    g (joined squareLaw A) = squareMix (g (3 / 5)) (g (2 / 5)) (g 0) A := by
  obtain ⟨i,hi⟩ : A.Nonempty := card_pos.mp (by omega)
  have never : ¬ ((∀ k ∈ A, k.1 = i.1) ∧ ∀ k ∈ A, k.2 = i.2) := by
    rintro ⟨a,b⟩
    have : A ⊆ {i} := fun k hk => mem_singleton.mpr (Prod.ext (a k hk) (b k hk))
    have := card_le_card this
    rw [card_singleton] at this
    omega
  rw [square_joined,squareMix]
  unfold rows columns
  rw [inside_labels _ hi,inside_labels _ hi]
  by_cases a : ∀ k ∈ A, k.1 = i.1
  · rw [if_pos a,if_neg fun b => never ⟨a,b⟩]
    norm_num
  · rw [if_neg a]
    by_cases b : ∀ k ∈ A, k.2 = i.2
    · rw [if_pos b]
      norm_num
    · rw [if_neg b]
      norm_num

/-- The profile in generation `m + 1`. -/
theorem square_discrete (m : ℕ) : discreteProfile squareLaw (m + 1) =
    max ((3 / 5) ^ (m + 1)) (2 * ((3 / 5) ^ (m + 1) + (2 / 5) ^ (m + 1)) / 3) := by
  have e : discreteProfile squareLaw (m + 1) =
      timeProfile (squareMix ((3 / 5) ^ (m + 1)) ((2 / 5) ^ (m + 1)) 0) :=
    profile_congr fun A hA => by
      have := square_mixes (fun x => x ^ (m + 1)) hA
      simpa only [ne_eq,Nat.add_eq_zero_iff,one_ne_zero,and_false,not_false_eq_true,zero_pow]
        using this
  rw [e,square_profile (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)]
  congr 1
  ring

/-- The values `2/3` and `9/25`. The full square wins in one generation and a
row wins in two. -/
theorem square_one_two : discreteProfile squareLaw 1 = 2 / 3 ∧ discreteProfile squareLaw 2 = 9 / 25 ∧
    altPrice (fun A => joined squareLaw A ^ 1) univ = 2 / 3 ∧
    altPrice (fun A => joined squareLaw A ^ 2) rowPair = 9 / 25 ∧
    (9 / 25 : ℝ) < (2 / 3) ^ 2 := by
  have a := square_discrete 0
  have b := square_discrete 1
  norm_num at a b
  refine ⟨a,b,?_,?_,by norm_num⟩
  · rw [alt_congr (z' := squareMix ((3 / 5) ^ 1) ((2 / 5) ^ 1) (0 ^ 1)) (fun A hA =>
      square_mixes (fun x => x ^ 1) hA) univ,(square_values _ _ _).2.2.2.2]
    norm_num
  · rw [alt_congr (z' := squareMix ((3 / 5) ^ 2) ((2 / 5) ^ 2) (0 ^ 2)) (fun A hA =>
      square_mixes (fun x => x ^ 2) hA) rowPair,(square_values _ _ _).1]
    norm_num

/-- The square itself gives the supremum of the example. -/
theorem square_answers {Y : Square → Type} [∀ i, Fintype (Y i)] [∀ i, Nontrivial (Y i)] :
    IsLUB {r | ∃ p : (∀ i, Y i) → ℝ, Prob p ∧ 0 < TC p ∧
      TC (recomb squareLaw p) / TC p = r} (2 / 3) ∧
    IsLUB {r | ∃ p : (∀ i, Y i) → ℝ, Prob p ∧ 0 < TC p ∧
      TC (recomb squareLaw (recomb squareLaw p)) / TC p = r} (9 / 25) := by
  have a := discrete_supremum (Y := Y) (by decide) prob_square 1
  have b := discrete_supremum (Y := Y) (by decide) prob_square 2
  rw [square_one_two.1] at a
  rw [square_one_two.2.1] at b
  exact ⟨a,b⟩

/-- The sum with `y = exp (-t/5)`. -/
theorem square_mix_flow (t : ℝ) {A : Finset Square} (hA : 2 ≤ A.card) :
    exp (-(t * (1 - joined squareLaw A))) =
      squareMix (exp (-t / 5) ^ 2) (exp (-t / 5) ^ 3) (exp (-t / 5) ^ 5) A := by
  have h := square_mixes (fun x => exp (-(t * (1 - x)))) hA
  have e (n : ℕ) (x : ℝ) (hx : 1 - x = n / 5) : exp (-(t * (1 - x))) = exp (-t / 5) ^ n := by
    rw [← exp_nat_mul,hx]
    congr 1
    ring
  rw [e 2 (3 / 5) (by norm_num),e 3 (2 / 5) (by norm_num),e 5 0 (by norm_num)] at h
  exact h

/-- The candidates in continuous time. -/
theorem square_flow_values (t : ℝ) :
    let z := fun A : Finset Square => exp (-(t * (1 - joined squareLaw A)))
    let y := exp (-t / 5)
    altPrice z rowPair = y ^ 2 ∧ altPrice z triple = (y ^ 2 + y ^ 3) / 2 ∧
      altPrice z univ = (2 * y ^ 2 + 2 * y ^ 3 - y ^ 5) / 3 := by
  intro z y
  have e (S : Finset Square) : altPrice z S = altPrice (squareMix (y ^ 2) (y ^ 3) (y ^ 5)) S :=
    alt_congr (fun A hA => square_mix_flow t hA) S
  obtain ⟨a,_,_,b,c⟩ := square_values (y ^ 2) (y ^ 3) (y ^ 5)
  exact ⟨(e _).trans a,(e _).trans b,(e _).trans c⟩

theorem square_flow {t : ℝ} (ht : 0 ≤ t) : flowProfile squareLaw t =
    max (exp (-t / 5) ^ 2)
      ((2 * exp (-t / 5) ^ 2 + 2 * exp (-t / 5) ^ 3 - exp (-t / 5) ^ 5) / 3) := by
  have one : exp (-t / 5) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e : flowProfile squareLaw t = timeProfile
      (squareMix (exp (-t / 5) ^ 2) (exp (-t / 5) ^ 3) (exp (-t / 5) ^ 5)) :=
    profile_congr fun A hA => square_mix_flow t hA
  rw [e,square_profile (pow_le_pow_of_le_one (exp_pos _).le one (by norm_num))
    (pow_le_pow_of_le_one (exp_pos _).le one (by norm_num))]

/-- The whole square beats a row strictly before the time `5 log ((1+√5)/2)`,
ties there, and loses afterwards. -/
theorem square_switch {t : ℝ} (ht : 0 < t) :
    let y := exp (-t / 5)
    (2 * y ^ 2 + 2 * y ^ 3 - y ^ 5) / 3 - y ^ 2 = y ^ 2 * (1 - y) * (y ^ 2 + y - 1) / 3 ∧
    (y ^ 2 < (2 * y ^ 2 + 2 * y ^ 3 - y ^ 5) / 3 ↔ t < 5 * log ((1 + √5) / 2)) ∧
    (y ^ 2 = (2 * y ^ 2 + 2 * y ^ 3 - y ^ 5) / 3 ↔ t = 5 * log ((1 + √5) / 2)) := by
  intro y
  have pos : 0 < y := exp_pos _
  have one : y < 1 := exp_lt_one_iff.mpr (by linarith)
  have id : (2 * y ^ 2 + 2 * y ^ 3 - y ^ 5) / 3 - y ^ 2 =
      y ^ 2 * (1 - y) * (y ^ 2 + y - 1) / 3 := by ring
  let g := (1 + √5) / 2
  have s5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have s0 : 0 < √5 := sqrt_pos.mpr (by norm_num)
  have gp : 0 < g := by positivity
  have gg : g ^ 2 = g + 1 := by simp only [g]; linarith
  have f : y ^ 2 + y - 1 = (y - g⁻¹) * (y + g) := by
    have : g⁻¹ = g - 1 := inv_eq_of_mul_eq_one_right (by linarith)
    rw [this]
    linarith
  have k : 0 < y ^ 2 * (1 - y) := mul_pos (by positivity) (by linarith)
  have cmp : g⁻¹ < y ↔ t < 5 * log g := by
    rw [← log_lt_log_iff (inv_pos.mpr gp) pos,log_inv,log_exp]
    constructor <;> intro h <;> linarith
  have eqn : g⁻¹ = y ↔ t = 5 * log g := by
    rw [← log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (inv_pos.mpr gp)) (Set.mem_Ioi.mpr pos),log_inv,
      log_exp]
    constructor <;> intro h <;> linarith
  refine ⟨id,?_,?_⟩
  · rw [← sub_pos,id,← cmp,f]
    constructor
    · intro h
      by_contra no
      have : (y - g⁻¹) * (y + g) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      nlinarith
    · intro h
      have : 0 < (y - g⁻¹) * (y + g) := mul_pos (by linarith) (by linarith)
      positivity
  · rw [eq_comm,← sub_eq_zero,id,← eqn,f]
    constructor
    · intro h
      have z : (y - g⁻¹) * (y + g) = 0 := by
        rcases mul_eq_zero.mp (by linarith : y ^ 2 * (1 - y) * ((y - g⁻¹) * (y + g)) = 0) with a | a
        · exact (k.ne' a).elim
        · exact a
      rcases mul_eq_zero.mp z with a | a
      · linarith
      · linarith
    · intro h
      rw [h]
      ring

/-- A triple never beats a row. -/
theorem square_triple {t : ℝ} (ht : 0 ≤ t) :
    (exp (-t / 5) ^ 2 + exp (-t / 5) ^ 3) / 2 ≤ exp (-t / 5) ^ 2 := by
  have one : exp (-t / 5) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have := pow_le_pow_of_le_one (exp_pos (-t / 5)).le one (by norm_num : 2 ≤ 3)
  linarith

end Recomb
#print axioms Recomb.square_shapes
#print axioms Recomb.square_profile
#print axioms Recomb.square_discrete
#print axioms Recomb.square_answers
#print axioms Recomb.square_flow_values
#print axioms Recomb.square_flow
#print axioms Recomb.square_switch
