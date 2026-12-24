import Bits
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Theorem 1 as an exact supremum over the inputs on fixed finite alphabets,
also with strictly positive inputs. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real Filter Topology
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  {w : Partition V → ℝ} {p : (∀ i, Y i) → ℝ}

/-- A continuous formula for total correlation. -/
def corr (p : (∀ i, Y i) → ℝ) : ℝ :=
  ∑ i, ∑ a : Y i, negMulLog (site p i a) - ∑ y, negMulLog (p y)

theorem tc_corr (hp : Prob p) : TC p = corr p := by
  have e : ent p univ = ∑ y, negMulLog (p y) := by
    unfold ent
    simp only [marg_univ,negMulLog,neg_mul,mul_neg]
  rw [tc_entropy hp,corr,e]
  simp only [ent_single]

theorem cont_site (i : V) (a : Y i) : Continuous fun p : (∀ i, Y i) → ℝ => site p i a := by
  classical
  unfold site
  refine continuous_finsetSum _ fun x _ => ?_
  split_ifs
  · exact continuous_apply x
  · exact continuous_const

theorem cont_marg (S : Finset V) (y : ∀ i, Y i) :
    Continuous fun p : (∀ i, Y i) → ℝ => marg p S y := by
  classical
  unfold marg
  refine continuous_finsetSum _ fun x _ => ?_
  split_ifs
  · exact continuous_apply x
  · exact continuous_const

theorem cont_corr : Continuous (corr (Y := Y)) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    continuous_negMulLog.comp (cont_site i a)).sub
    (continuous_finsetSum _ fun y _ => continuous_negMulLog.comp (continuous_apply y))

theorem cont_split (P : Partition V) :
    Continuous fun p : (∀ i, Y i) → ℝ => splitLaw P p :=
  continuous_pi fun y => continuous_finsetProd _ fun B _ => cont_marg B y

theorem cont_recomb (w : Partition V → ℝ) :
    Continuous fun p : (∀ i, Y i) → ℝ => recomb w p :=
  continuous_pi fun y => continuous_finsetSum _ fun P _ =>
    continuous_const.mul ((continuous_apply y).comp (cont_split P))

/-- A small amount of the uniform law. -/
def blend (p : (∀ i, Y i) → ℝ) (δ : ℝ) (y : ∀ i, Y i) : ℝ :=
  (1 - δ) * p y + δ * (Fintype.card (∀ i, Y i) : ℝ)⁻¹

theorem word_exists (hp : Prob p) : Nonempty (∀ i, Y i) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hp.sum
  rw [univ_eq_empty,sum_empty] at this
  exact zero_ne_one this

theorem blend_pos (hp : Prob p) {δ : ℝ} (lo : 0 < δ) (hi : δ ≤ 1) (y : ∀ i, Y i) :
    0 < blend p δ y := by
  have := word_exists hp
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hp.nn y)) (by positivity)

theorem prob_blend (hp : Prob p) {δ : ℝ} (lo : 0 < δ) (hi : δ ≤ 1) : Prob (blend p δ) := by
  have := word_exists hp
  refine ⟨fun y => (blend_pos hp lo hi y).le,?_⟩
  unfold blend
  rw [sum_add_distrib,← mul_sum,hp.sum,sum_const,card_univ,nsmul_eq_mul]
  have : (Fintype.card (∀ i, Y i) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem blend_tendsto (p : (∀ i, Y i) → ℝ) : Tendsto (blend p) (𝓝[>] 0) (𝓝 p) := by
  have c : Continuous (blend p) := continuous_pi fun y => by
    unfold blend
    fun_prop
  have z : blend p 0 = p := by
    funext y
    simp [blend]
  have := c.tendsto 0
  rw [z] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- Strictly positive laws near a given law with nearly the same ratio. -/
theorem positive_near (hw : Prob w) (hp : Prob p) (pos : 0 < TC p) {r : ℝ}
    (hr : r < TC (recomb w p) / TC p) {U : Set ((∀ i, Y i) → ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, (∀ y, 0 < q y) ∧ Prob q ∧ 0 < TC q ∧ r < TC (recomb w q) / TC q := by
  rw [lt_div_iff₀ pos] at hr
  have a : ∀ᶠ q in 𝓝 p, 0 < corr q :=
    cont_corr.continuousAt.eventually_const_lt (by rwa [← tc_corr hp])
  have b : ∀ᶠ q in 𝓝 p, r * corr q < corr (recomb w q) := by
    have c1 : Continuous fun q : (∀ i, Y i) → ℝ => r * corr q := continuous_const.mul cont_corr
    refine c1.continuousAt.eventually_lt (cont_corr.comp (cont_recomb w)).continuousAt ?_
    change r * corr p < corr (recomb w p)
    rwa [← tc_corr hp,← tc_corr (prob_recomb hw hp)]
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
  have pos' : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,h1,h2,h3,h4,h5⟩ := ((((blend_tendsto p).eventually a).and
    (((blend_tendsto p).eventually b).and (small.and (pos'.and
      ((blend_tendsto p).eventually hU)))))).exists
  have q := prob_blend hp h4 h3
  refine ⟨blend p δ,h5,blend_pos hp h4 h3,q,by rwa [tc_corr q],?_⟩
  rw [tc_corr q,tc_corr (prob_recomb hw q),lt_div_iff₀ h1]
  exact h2

/-- One letter with probability one. -/
def atom {X : Type} (a : X) : X → ℝ := by
  classical exact fun x => if x = a then 1 else 0

theorem prob_atom {X : Type} [Fintype X] (a : X) : Prob (atom a) := by
  classical
  refine ⟨fun x => ite_nonneg zero_le_one le_rfl,?_⟩
  simp [atom]

theorem atom_self {X : Type} (a : X) : atom a a = 1 := if_pos rfl

theorem atom_off {X : Type} {a x : X} (h : x ≠ a) : atom a x = 0 := if_neg h

variable {S : Finset V} {a b : ∀ i, Y i → ℝ}

theorem bitWords_pos (hS : 2 ≤ S.card) (ha : ∀ i, Prob (a i)) (hb : ∀ i, Prob (b i))
    (apart : ∀ i ∈ S, ∀ x, a i x = 0 ∨ b i x = 0) {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    0 < TC (bitWords S u lo hi a b) := by
  rw [(bitWords_tc S lo hi ha hb apart (fun _ => 0)).1,bit_tc S lo hi (card_pos.mp (by omega))]
  exact mul_pos (card_gap hS) (binEntropy_pos lo hi)

theorem bitWords_ratio (hw : Prob w) (hS : 2 ≤ S.card) (ha : ∀ i, Prob (a i))
    (hb : ∀ i, Prob (b i)) (apart : ∀ i ∈ S, ∀ x, a i x = 0 ∨ b i x = 0) {u : ℝ}
    (lo : 0 < u) (hi : u < 1) :
    price w S - Fintype.card V * HE w / ((S.card - 1) * log u⁻¹) ≤
      TC (recomb w (bitWords S u lo hi a b)) / TC (bitWords S u lo hi a b) := by
  obtain ⟨e,f,_⟩ := bitWords_tc S lo hi ha hb apart w
  rw [e,f]
  exact bit_ratio S lo hi hw hS

/-- Rare bits come as close to the price of `S` as desired. -/
theorem near_price (hw : Prob w) (hS : 2 ≤ S.card) (ha : ∀ i, Prob (a i))
    (hb : ∀ i, Prob (b i)) (apart : ∀ i ∈ S, ∀ x, a i x = 0 ∨ b i x = 0) {r : ℝ}
    (hr : r < price w S) :
    ∃ η > 0, ∀ u (lo : 0 < u) (hi : u < 1), u < η →
      r < TC (recomb w (bitWords S u lo hi a b)) / TC (bitWords S u lo hi a b) := by
  have gap := card_gap hS
  let K := Fintype.card V * HE w / ((S.card : ℝ) - 1)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (he_nonneg hw)) gap.le
  have d : 0 < price w S - r := sub_pos.mpr hr
  let L := K / (price w S - r) + 1
  have hL : 0 < L := by positivity
  refine ⟨exp (-L),exp_pos _,fun u lo hi small => lt_of_lt_of_le ?_
    (bitWords_ratio hw hS ha hb apart lo hi)⟩
  have l : L < log u⁻¹ := by
    rw [log_inv,lt_neg]
    exact (log_lt_iff_lt_exp lo).mpr small
  have e : Fintype.card V * HE w / (((S.card : ℝ) - 1) * log u⁻¹) = K / log u⁻¹ := by
    rw [div_mul_eq_div_div]
  rw [e,lt_sub_comm,div_lt_iff₀ (hL.trans l)]
  have k : K < (price w S - r) * L := by
    have : (price w S - r) * L = K + (price w S - r) := by
      simp only [L]
      field_simp
    linarith
  exact k.trans (mul_lt_mul_of_pos_left l d)

/-- Strictly positive inputs approach the coefficient. -/
theorem approach [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) {r : ℝ}
    (hr : r < coef w univ) : ∃ p : (∀ i, Y i) → ℝ,
      (∀ y, 0 < p y) ∧ Prob p ∧ 0 < TC p ∧ r < TC (recomb w p) / TC p := by
  obtain ⟨S,_,hS,e⟩ := coef_attained (w := w) (D := univ) (by rwa [card_univ])
  rw [← e] at hr
  choose α β ne using fun i => exists_pair_ne (Y i)
  have ha (i : V) := prob_atom (α i)
  have hb (i : V) := prob_atom (β i)
  have apart : ∀ i ∈ S, ∀ x, atom (α i) x = 0 ∨ atom (β i) x = 0 := by
    intro i _ x
    by_cases h : x = α i
    · exact .inr (atom_off (h ▸ ne i))
    · exact .inl (atom_off h)
  obtain ⟨η,pos,near⟩ := near_price hw hS ha hb apart hr
  let u := min (η / 2) (1 / 2)
  have lo : 0 < u := lt_min (by linarith) (by norm_num)
  have hi : u < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have small : u < η := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨q,_,h⟩ := positive_near hw (bitWords_prob S lo hi ha hb)
    (bitWords_pos hS ha hb apart lo hi) (near u lo hi small) univ_mem
  exact ⟨q,h⟩

theorem ratio_le (hw : Prob w) (hp : Prob p) (pos : 0 < TC p) :
    TC (recomb w p) / TC p ≤ coef w univ := (div_le_iff₀ pos).mpr (contract hw hp)

/-- Theorem 1 with strictly positive inputs. -/
theorem positive_supremum [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) :
    IsLUB {r | ∃ p : (∀ i, Y i) → ℝ, (∀ y, 0 < p y) ∧ Prob p ∧ 0 < TC p ∧
      TC (recomb w p) / TC p = r} (coef w univ) := by
  constructor
  · rintro r ⟨p,_,hp,pos,rfl⟩
    exact ratio_le hw hp pos
  · intro r hr
    by_contra h
    obtain ⟨p,h1,h2,h3,h4⟩ := approach (Y := Y) hV hw (not_le.mp h)
    exact absurd (hr ⟨p,h1,h2,h3,rfl⟩) (not_le.mpr h4)

/-- Theorem 1. The largest remaining fraction of the total correlation, for
every choice of finite alphabets with at least two letters. -/
theorem supremum [∀ i, Nontrivial (Y i)] (hV : 2 ≤ Fintype.card V) (hw : Prob w) :
    IsLUB {r | ∃ p : (∀ i, Y i) → ℝ, Prob p ∧ 0 < TC p ∧
      TC (recomb w p) / TC p = r} (coef w univ) := by
  constructor
  · rintro r ⟨p,hp,pos,rfl⟩
    exact ratio_le hw hp pos
  · intro r hr
    exact (positive_supremum (Y := Y) hV hw).2 fun s ⟨p,_,h⟩ => hr ⟨p,h⟩

end Recomb
#print axioms Recomb.positive_near
#print axioms Recomb.near_price
#print axioms Recomb.approach
#print axioms Recomb.positive_supremum
#print axioms Recomb.supremum
