import Channel
import Sharp

/-! One rare bit repeated on `S`, read through independent letters. The input
and output total correlations are explicit up to the information about the
partition. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V]

theorem coin_uncertainty (u : ℝ) (lo : 0 < u) (hi : u < 1) :
    uncertainty (coin u lo hi) = binEntropy u := by
  rw [uncertainty,Fintype.sum_bool,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [coin,negMulLog,ite_true,Bool.false_eq_true,ite_false]
  ring

/-- The word with the same bit on `S` and zeros elsewhere. -/
def bitLaw (S : Finset V) (u : ℝ) (lo : 0 < u) (hi : u < 1) : (∀ _ : V, Bool) → ℝ :=
  array (coin u lo hi) (repeatOn S)

variable (S : Finset V) {u : ℝ} (lo : 0 < u) (hi : u < 1)

theorem bit_prob : Prob (bitLaw S u lo hi) := array_prob _ _

theorem bit_marg (T : Finset V) (y : ∀ _ : V, Bool) :
    marg (bitLaw S u lo hi) T y = cyl (bitLaw S u lo hi) T y := by
  classical
  unfold marg cyl
  exact sum_congr rfl fun x _ => by congr

theorem bit_ent (T : Finset V) : ent (bitLaw S u lo hi) T = binEntropy u * hit S T := by
  have h : ent (bitLaw S u lo hi) T = entropy (bitLaw S u lo hi) T := by
    unfold ent entropy
    exact sum_congr rfl fun y _ => by rw [bit_marg]
  rw [h,bitLaw,array_ent,coin_entropy,coin_uncertainty]

theorem bit_tc (hS : S.Nonempty) : TC (bitLaw S u lo hi) = (S.card - 1) * binEntropy u := by
  rw [tc_entropy (bit_prob S lo hi)]
  simp only [bit_ent,← mul_sum]
  have a : ∑ i, hit S {i} = S.card := hit_sum S
  have b : hit S univ = 1 := by simp [hit,hS]
  rw [a,b]
  ring

theorem bit_split (hS : S.Nonempty) (P : Partition V) :
    TC (splitLaw P (bitLaw S u lo hi)) = (S.card - meets P S) * binEntropy u := by
  have a : ∑ B ∈ P.parts, hit S B = meets P S := by
    unfold hit meets
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp only [inter_comm]
  have b : hit S univ = 1 := by simp [hit,hS]
  rw [tc_split (bit_prob S lo hi),bit_tc S lo hi hS,blockLoss]
  simp only [bit_ent,← mul_sum,a,b]
  ring

/-- The word of zeros carries the rest of the mass. -/
theorem bit_zero (hS : S.Nonempty) : bitLaw S u lo hi (fun _ => false) = 1 - u := by
  classical
  obtain ⟨i,hi'⟩ := hS
  have t : (fun j => repeatOn S j true) ≠ fun _ => false := fun h => by
    have := congrFun h i
    simp [repeatOn,hi'] at this
  have f : (fun j => repeatOn S j false) = fun _ => false := by
    funext j
    simp [repeatOn]
  simp only [bitLaw,array,push,Fintype.sum_bool]
  rw [if_neg t,if_pos f]
  simp [coin]

/-- Outside `S` the hidden letter is always zero. -/
theorem bit_support {e : ∀ _ : V, Bool} (h : bitLaw S u lo hi e ≠ 0) :
    ∃ b : Bool, e = fun i => repeatOn S i b := by
  classical
  unfold bitLaw array push at h
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases c : (fun i => repeatOn S i b) = e
  · exact ⟨b,c.symm⟩
  · rw [if_neg c] at hb
    exact (hb rfl).elim

variable {w : Partition V → ℝ}

/-- The information about the partition, equation (4). -/
theorem bit_hidden (hw : Prob w) (hS : S.Nonempty) :
    0 ≤ hiddenCost w (bitLaw S u lo hi) ∧
    hiddenCost w (bitLaw S u lo hi) ≤ (1 - (1 - u) ^ Fintype.card V) * HE w ∧
      (1 - (1 - u) ^ Fintype.card V) * HE w ≤ Fintype.card V * u * HE w := by
  have h := hidden_bounds hw (bit_prob S lo hi) fun _ => false
  rwa [bit_zero S lo hi hS,sub_sub_cancel] at h

/-- Equality in the averaged comparison for the repeated bit. -/
theorem bit_output (hw : Prob w) (hS : S.Nonempty) :
    TC (recomb w (bitLaw S u lo hi)) + hiddenCost w (bitLaw S u lo hi) =
      (S.card - meanMeets w S) * binEntropy u := by
  rw [balance hw (bit_prob S lo hi)]
  simp only [bit_split S lo hi hS,sub_mul,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul,hw.sum,
    one_mul]
  rfl

theorem bin_ge (lo : 0 < u) (hi : u < 1) : u * log u⁻¹ ≤ binEntropy u := by
  unfold binEntropy
  exact le_add_of_nonneg_right (mul_nonneg (by linarith)
    (log_nonneg ((one_le_inv₀ (by linarith)).mpr (by linarith))))

/-- Loss of the ratio on a repeated bit. -/
theorem bit_ratio (hw : Prob w) (hS : 2 ≤ S.card) :
    price w S - Fintype.card V * HE w / ((S.card - 1) * log u⁻¹) ≤
      TC (recomb w (bitLaw S u lo hi)) / TC (bitLaw S u lo hi) := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  have gap := card_gap hS
  have lg : 0 < log u⁻¹ := log_pos ((one_lt_inv₀ lo).mpr hi)
  have bin := bin_ge lo hi
  have pos : 0 < binEntropy u := (mul_pos lo lg).trans_le bin
  have out := bit_output S lo hi hw ne
  obtain ⟨_,a,b⟩ := bit_hidden S lo hi hw ne
  have T := bit_tc S lo hi ne
  rw [T,le_div_iff₀ (mul_pos gap pos),sub_mul]
  have e : price w S * ((S.card - 1) * binEntropy u) = (S.card - meanMeets w S) * binEntropy u := by
    rw [price]
    field_simp
  rw [e]
  have f : Fintype.card V * u * HE w ≤
      Fintype.card V * HE w / ((S.card - 1) * log u⁻¹) * ((S.card - 1) * binEntropy u) := by
    have g : Fintype.card V * HE w / ((S.card - 1) * log u⁻¹) * ((S.card - 1) * binEntropy u) =
        Fintype.card V * HE w * (binEntropy u / log u⁻¹) := by
      field_simp
    rw [g]
    have k : u ≤ binEntropy u / log u⁻¹ := (le_div_iff₀ lg).mpr bin
    calc
      _ = Fintype.card V * HE w * u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k (mul_nonneg (Nat.cast_nonneg _) (he_nonneg hw))
  linarith

variable {Y : V → Type} [∀ i, Fintype (Y i)]

/-- The rare bit read through independent letters: `b` when the bit is one,
`a` when it is zero, and `a` alone outside `S`. -/
def bitWords (S : Finset V) (u : ℝ) (lo : 0 < u) (hi : u < 1) (a b : ∀ i, Y i → ℝ) :
    (∀ i, Y i) → ℝ :=
  noisy (fun i (e : Bool) => if e then b i else a i) (bitLaw S u lo hi)

variable {a b : ∀ i, Y i → ℝ}

theorem bitWords_prob (ha : ∀ i, Prob (a i)) (hb : ∀ i, Prob (b i)) :
    Prob (bitWords S u lo hi a b) := by
  refine prob_noisy (fun i e => ?_) (bit_prob S lo hi)
  cases e
  · exact ha i
  · exact hb i

/-- Explicit mixture of two product laws. -/
theorem bitWords_value (y : ∀ i, Y i) : bitWords S u lo hi a b y =
    u * ∏ i, (if i ∈ S then b i (y i) else a i (y i)) + (1 - u) * ∏ i, a i (y i) := by
  classical
  unfold bitWords noisy
  have h := eval_array (coin u lo hi) (repeatOn S)
    fun e => ∏ i, (if e i then b i else a i) (y i)
  refine h.trans ?_
  rw [Fintype.sum_bool]
  have t : ∏ i, (if repeatOn S i true then b i else a i) (y i) =
      ∏ i, (if i ∈ S then b i (y i) else a i (y i)) := prod_congr rfl fun i _ => by
    by_cases h : i ∈ S <;> simp [repeatOn,h]
  have f : ∏ i, (if repeatOn S i false then b i else a i) (y i) = ∏ i, a i (y i) :=
    prod_congr rfl fun i _ => by simp [repeatOn]
  rw [t,f]
  simp [coin]

/-- Disjoint supports on `S` make the bit readable. -/
theorem bit_reads (apart : ∀ i ∈ S, ∀ x, a i x = 0 ∨ b i x = 0) :
    ∃ d : ∀ i, Y i → Bool, Reads (fun i (e : Bool) => if e then b i else a i) d
      (bitLaw S u lo hi) := by
  classical
  refine ⟨fun i x => if i ∈ S ∧ b i x ≠ 0 then true else false,fun e he i x hx => ?_⟩
  obtain ⟨c,rfl⟩ := bit_support S lo hi he
  by_cases hS : i ∈ S
  · cases c
    · simp only [repeatOn,if_pos hS] at hx ⊢
      have := (apart i hS x).resolve_left (by simpa using hx)
      simp [this]
    · simp only [repeatOn,if_pos hS] at hx ⊢
      have : b i x ≠ 0 := by simpa using hx
      simp [hS,this]
  · simp [repeatOn,hS]

theorem bitWords_tc (ha : ∀ i, Prob (a i)) (hb : ∀ i, Prob (b i))
    (apart : ∀ i ∈ S, ∀ x, a i x = 0 ∨ b i x = 0) (w : Partition V → ℝ) :
    TC (bitWords S u lo hi a b) = TC (bitLaw S u lo hi) ∧
    TC (recomb w (bitWords S u lo hi a b)) = TC (recomb w (bitLaw S u lo hi)) ∧
    hiddenCost w (bitWords S u lo hi a b) = hiddenCost w (bitLaw S u lo hi) := by
  obtain ⟨d,hd⟩ := bit_reads S lo hi apart
  have hk (i : V) (e : Bool) : Prob (if e then b i else a i) := by
    cases e
    · exact ha i
    · exact hb i
  exact ⟨tc_noisy hk hd,tc_recomb_noisy hk hd w,hidden_noisy hk hd w⟩

end Recomb
#print axioms Recomb.bit_tc
#print axioms Recomb.bit_hidden
#print axioms Recomb.bit_output
#print axioms Recomb.bit_ratio
#print axioms Recomb.bitWords_value
#print axioms Recomb.bitWords_tc
