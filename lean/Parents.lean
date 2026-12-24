import LargeTimes
import Tagged

/-! Independent choices of parents. Equal choices form a block. A set stays
together with probability equal to a power sum of the parent weights. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {J : Type} [Fintype J] [DecidableEq J]

/-- The partition into sites with equal labels. -/
def ofLabels (x : V → J) : Partition V := Finpartition.ofSetoid (Setoid.ker x)

theorem ofLabels_part (x : V → J) (i j : V) :
    (ofLabels x).part i = (ofLabels x).part j ↔ x i = x j := by
  rw [Finpartition.part_eq_iff_mem _ ((ofLabels x).part_mem.mpr (mem_univ j))]
  unfold ofLabels
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

theorem inside_labels (x : V → J) {A : Finset V} {i : V} (hi : i ∈ A) :
    inside (ofLabels x) A = if ∀ k ∈ A, x k = x i then 1 else 0 := by
  rw [inside_eq _ ⟨i,hi⟩]
  have e : (∃ B ∈ (ofLabels x).parts, A ⊆ B) ↔ ∀ k ∈ A, x k = x i := by
    constructor
    · rintro ⟨B,hB,sub⟩ k hk
      rw [← ofLabels_part,(ofLabels x).part_eq_of_mem hB (sub hk),
        (ofLabels x).part_eq_of_mem hB (sub hi)]
    · intro h
      refine ⟨(ofLabels x).part i,(ofLabels x).part_mem.mpr (mem_univ i),fun k hk => ?_⟩
      rw [← (ofLabels_part x k i).mpr (h k hk)]
      exact (ofLabels x).mem_part (mem_univ k)
  simp only [e]

/-- Law of the partition when every site chooses independently with weights
`s`. -/
def parents (V : Type) [Fintype V] [DecidableEq V] (s : J → ℝ) (P : Partition V) : ℝ :=
  ∑ x : V → J, if ofLabels x = P then ∏ i, s (x i) else 0

theorem parents_expect (s : J → ℝ) (F : Partition V → ℝ) :
    ∑ P, parents V s P * F P = ∑ x : V → J, (∏ i, s (x i)) * F (ofLabels x) := by
  unfold parents
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq univ (ofLabels x),if_pos (mem_univ _)]

variable {s : J → ℝ}

theorem prob_parents (hs : Prob s) : Prob (parents V s) := by
  constructor
  · exact fun P => sum_nonneg fun x _ => ite_nonneg (prod_nonneg fun i _ => hs.nn _) le_rfl
  · have h := parents_expect (V := V) s fun _ => 1
    simp only [mul_one] at h
    rw [h,← Fintype.prod_sum fun (_ : V) a => s a]
    simp [hs.sum]

theorem joined_parents (hs : Prob s) {A : Finset V} (hA : A.Nonempty) :
    joined (parents V s) A = ∑ j, s j ^ A.card := by
  obtain ⟨i,hi⟩ := hA
  unfold joined
  rw [parents_expect]
  have e (x : V → J) : (∏ i, s (x i)) * inside (ofLabels x) A =
      ∑ j, ∏ k, s (x k) * if k ∈ A → x k = j then 1 else 0 := by
    have g (j : J) : ∏ k, s (x k) * (if k ∈ A → x k = j then (1 : ℝ) else 0) =
        (∏ k, s (x k)) * if ∀ k ∈ A, x k = j then 1 else 0 := by
      rw [prod_mul_distrib,prod_boole]
      simp only [mem_univ,true_imp_iff]
    simp only [g,← mul_sum]
    congr 1
    rw [inside_labels x hi]
    by_cases h : ∀ k ∈ A, x k = x i
    · rw [if_pos h,sum_eq_single (x i)]
      · rw [if_pos h]
      · intro j _ ne
        exact if_neg fun f => ne (f i hi).symm
      · simp
    · rw [if_neg h]
      refine (sum_eq_zero fun j _ => if_neg fun f => h fun k hk => ?_).symm
      rw [f k hk,f i hi]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Fintype.prod_sum fun (k : V) a => s a * if k ∈ A → a = j then 1 else 0]
  have f (k : V) : ∑ a, s a * (if k ∈ A → a = j then (1 : ℝ) else 0) = if k ∈ A then s j else 1 := by
    by_cases h : k ∈ A
    · simp [h]
    · simp [h,hs.sum]
  simp only [f]
  rw [Fintype.prod_ite_mem,prod_const]

/-- Two fair parents. -/
def fairParents : Bool → ℝ := fun _ => 1 / 2

theorem prob_fair : Prob fairParents := ⟨fun _ => by norm_num [fairParents],by simp [fairParents]⟩

theorem fair_joined {A : Finset V} (hA : A.Nonempty) :
    joined (parents V fairParents) A = 2 * (1 / 2) ^ A.card := by
  rw [joined_parents prob_fair hA]
  simp [fairParents,two_mul]

/-- The alternating sum of a power, for one common weight. -/
theorem bracket_alt {q : ℝ} (hq : q ≠ 0) {S : Finset V} (hS : 2 ≤ S.card) :
    altPrice (fun A => q ^ (A.card - 1)) S = S.card / (S.card - 1) * bracket S.card q := by
  have gap := card_gap hS
  have pos : (S.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    exact this.ne'
  have b : ∑ A ∈ S.powerset, (-q) ^ A.card = (1 - q) ^ S.card := by
    have := prod_add (fun _ : V => -q) (fun _ => 1) S
    simp only [prod_const,one_pow,mul_one] at this
    rw [← this]
    ring
  have pt (A : Finset V) : sign A * q ^ (A.card - 1) * q =
      (-q) ^ A.card - (if A = ∅ then 1 else 0) + q * (if A.card = 1 then 1 else 0) := by
    by_cases h0 : A = ∅
    · simp [sign,h0]
    by_cases h1 : A.card = 1
    · simp [sign,h0,h1]
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
    rw [sign,if_pos (by omega),if_neg h0,if_neg h1,mul_assoc,← pow_succ,
      Nat.sub_add_cancel (by omega),← mul_pow]
    ring
  have one : ∑ A ∈ S.powerset, (if A.card = 1 then (1 : ℝ) else 0) = S.card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← powersetCard_eq_filter,card_powersetCard,
      Nat.choose_one_right]
  have e : (∑ A ∈ S.powerset, sign A * q ^ (A.card - 1)) * q = (1 - q) ^ S.card - 1 + q * S.card := by
    rw [sum_mul]
    simp only [pt]
    rw [sum_add_distrib,sum_sub_distrib,b,← mul_sum,one]
    simp
  rw [altPrice,eq_div_of_mul_eq hq e,bracket]
  field_simp
  ring

theorem fair_price (S : Finset V) (hS : 2 ≤ S.card) :
    price (parents V fairParents) S = 1 - (1 - (1 / 2) ^ (S.card - 1)) / (S.card - 1) := by
  have gap := card_gap hS
  have e : altPrice (joined (parents V fairParents)) S =
      altPrice (fun A => (1 / 2 : ℝ) ^ (A.card - 1)) S := by
    refine alt_congr (fun A hA => ?_) S
    rw [fair_joined (card_pos.mp (by omega : 0 < A.card))]
    conv_lhs => rw [show A.card = A.card - 1 + 1 by omega,pow_succ]
    ring
  have p : (1 / 2 : ℝ) ^ S.card = (1 / 2) ^ (S.card - 1) / 2 := by
    conv_lhs => rw [show S.card = S.card - 1 + 1 by omega,pow_succ]
    ring
  have pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  rw [price_joined (prob_parents prob_fair),e,bracket_alt (by norm_num) hS,bracket,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,p]
  field_simp
  ring

/-- With two fair parents the pair rate is one half. The best rate is smaller
for more than two sites. -/
theorem fair_rates (hV : 2 ≤ Fintype.card V) :
    PairRate (parents V fairParents) (1 / 2) ∧
    1 - coef (parents V fairParents) univ =
      (1 - (1 / 2) ^ (Fintype.card V - 1)) / (Fintype.card V - 1) := by
  constructor
  · have v {i j : V} (h : i ≠ j) : 1 - joined (parents V fairParents) {i,j} = 1 / 2 := by
      rw [fair_joined ⟨i,mem_insert_self _ _⟩,card_pair h]
      norm_num
    obtain ⟨i,j,h⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    refine ⟨⟨i,j,h,v h⟩,?_⟩
    rintro _ ⟨i,j,h,rfl⟩
    rw [v h]
  · have full : (univ : Finset V).card = Fintype.card V := card_univ
    have e : coef (parents V fairParents) univ = price (parents V fairParents) univ := by
      refine le_antisymm (coef_le (price_nonneg (prob_parents prob_fair) (by rwa [full]))
        fun S _ hS => ?_) (price_le Subset.rfl (by rwa [full]))
      rw [fair_price S hS,fair_price univ (by rwa [full]),full]
      refine sub_le_sub_left ?_ 1
      have mono : ∀ n : ℕ, 1 ≤ n → (1 - (1 / 2 : ℝ) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) ≤
          (1 - (1 / 2 : ℝ) ^ n) / (n : ℝ) := by
        intro n hn
        have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [div_le_div_iff₀ (by positivity) pos,pow_succ]
        push_cast
        have k : (n : ℝ) * (1 / 2) ^ n ≤ 2 * (1 - (1 / 2) ^ n) := by
          clear pos
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
              have q : (0 : ℝ) < (1 / 2) ^ n := by positivity
              rw [pow_succ]
              push_cast
              nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
        nlinarith
      have all : ∀ m n : ℕ, 1 ≤ m → m ≤ n → (1 - (1 / 2 : ℝ) ^ n) / (n : ℝ) ≤
          (1 - (1 / 2 : ℝ) ^ m) / (m : ℝ) := by
        intro m n hm h
        induction n, h using Nat.le_induction with
        | base => exact le_rfl
        | succ n h ih => exact (mono n (hm.trans h)).trans ih
      have r := all (S.card - 1) (Fintype.card V - 1) (by omega)
        (Nat.sub_le_sub_right (card_le_univ S) 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
        Nat.cast_one] at r
    rw [e,fair_price univ (by rwa [full]),full]
    ring

end Recomb
#print axioms Recomb.ofLabels_part
#print axioms Recomb.joined_parents
#print axioms Recomb.bracket_alt
#print axioms Recomb.fair_rates
