import Exact

/-! Theorem 3, first part. Limits of sharp sequences are product laws, and a
product law is a limit exactly when some maximizing set has a missing letter
at each of its sites. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real Filter Topology
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]
  {w : Partition V → ℝ} {p ρ : (∀ i, Y i) → ℝ}

/-- Product of given laws of the letters. -/
def product (q : ∀ i, Y i → ℝ) (y : ∀ i, Y i) : ℝ := ∏ i, q i (y i)

theorem marg_product {q : ∀ i, Y i → ℝ} (hq : ∀ i, Prob (q i)) (S : Finset V) (y : ∀ i, Y i) :
    marg (product q) S y = ∏ i ∈ S, q i (y i) := by
  classical
  have e : product q = noisy (E := fun _ => Unit) (fun i _ => q i) (fun _ => 1) := by
    funext y
    simp [noisy,product]
  rw [e,marg_noisy (d := fun _ _ => ()) (fun i _ => hq i) (fun _ _ _ _ _ => rfl)]
  simp [marg]

theorem prob_product {q : ∀ i, Y i → ℝ} (hq : ∀ i, Prob (q i)) : Prob (product q) := by
  classical
  refine ⟨fun y => prod_nonneg fun i _ => (hq i).nn _,?_⟩
  unfold product
  rw [← Fintype.prod_sum fun i a => q i a]
  simp [(hq _).sum]

theorem letter_exists {X : Type} [Fintype X] {q : X → ℝ} (hq : Prob q) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hq.sum
  rw [univ_eq_empty,sum_empty] at this
  exact zero_ne_one this

theorem site_product {q : ∀ i, Y i → ℝ} (hq : ∀ i, Prob (q i)) (i : V) (a : Y i) :
    site (product q) i a = q i a := by
  have y0 : ∀ j, Y j := fun j => (letter_exists (hq j)).some
  have h := marg_single (product q) i (Function.update y0 i a)
  rw [marg_product hq,prod_singleton,Function.update_self] at h
  exact h.symm

theorem prob_site (hp : Prob p) (i : V) : Prob (site p i) := by
  classical
  constructor
  · exact fun a => sum_nonneg fun x _ => ite_nonneg (hp.nn x) le_rfl
  · unfold site
    rw [sum_comm]
    simp [hp.sum]

theorem prodLaw_product (p : (∀ i, Y i) → ℝ) : prodLaw p = product (site p) := by
  funext y
  simp only [prodLaw,product,marg_single]

theorem prob_prodLaw (hp : Prob p) : Prob (prodLaw p) := by
  rw [prodLaw_product]
  exact prob_product (prob_site hp)

theorem hellinger_zero {X : Type} [Fintype X] {q r : X → ℝ} (hq : Prob q) (hr : Prob r)
    (h : H2 q r ≤ 0) : q = r := by
  have z := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (√(q x) - √(r x))).mp
    (le_antisymm h (sum_nonneg fun _ _ => sq_nonneg _))
  funext x
  have e := pow_eq_zero_iff two_ne_zero |>.mp (z x (mem_univ x))
  rw [← sq_sqrt (hq.nn x),sub_eq_zero.mp e,sq_sqrt (hr.nn x)]

theorem prodLaw_ac (hp : Prob p) (y : ∀ i, Y i) (h : prodLaw p y = 0) : p y = 0 := by
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp h
  exact le_antisymm ((marg_ge hp {i} y).trans hi.le) (hp.nn y)

/-- Zero total correlation means a product law. -/
theorem tc_zero (hp : Prob p) (h : TC p = 0) : prodLaw p = p :=
  (hellinger_zero hp (prob_prodLaw hp)
    ((entropy_lower hp (prob_prodLaw hp) (prodLaw_ac hp)).trans h.le)).symm

theorem tc_product (h : prodLaw p = p) : TC p = 0 := by
  unfold TC KL
  rw [h]
  refine sum_eq_zero fun y _ => ?_
  by_cases z : p y = 0
  · simp [z]
  · rw [div_self z,log_one,mul_zero]

/-- When the output says nothing about the partition it is a product law. -/
theorem hidden_zero (hw : Prob w) (c1 : coef w univ < 1) (hp : Prob p)
    (h : hiddenCost w p = 0) : TC (recomb w p) = 0 := by
  have s := stable_product (lawOn w hw) (fun P => rep P.1) c1 (controls_coef hw) (prob_tag hp)
  rw [cost_tag hw hp,h,sqrt_zero,mul_zero,averaged_tag hw hp] at s
  have hQ := prob_recomb hw hp
  have z : H2 (tag (recomb w p)) (blockLaw id (tag (recomb w p))) ≤ 0 := by
    rw [← hd_sq,le_antisymm s (hd_pos _ _)]
    simp
  have e := hellinger_zero (prob_tag hQ) (prob_block id (prob_tag hQ)) z
  refine tc_product (funext fun y => ?_)
  have v := congrFun e (labeled y)
  rw [tag_at,← cyl_full (blockLaw id _) (labeled y),prod_cyl _ (prob_tag hQ)] at v
  rw [v]
  exact prod_congr rfl fun i _ => (cyl_tag _ _ _).symm

/-- A continuous formula for the information about the partition. -/
def veil (w : Partition V → ℝ) (p : (∀ i, Y i) → ℝ) : ℝ :=
  ∑ P, w P * corr (splitLaw P p) - corr (recomb w p)

theorem hidden_veil (hw : Prob w) (hp : Prob p) : hiddenCost w p = veil w p := by
  have b := balance hw hp
  unfold veil
  rw [← tc_corr (prob_recomb hw hp)]
  simp only [← tc_corr (prob_split hp _)]
  linarith

theorem cont_veil (w : Partition V → ℝ) : Continuous (veil (Y := Y) w) :=
  (continuous_finsetSum _ fun P _ => continuous_const.mul (cont_corr.comp (cont_split P))).sub
    (cont_corr.comp (cont_recomb w))

/-- Sharp sequences of inputs. -/
def Sharpens (w : Partition V → ℝ) (p : ℕ → (∀ i, Y i) → ℝ) : Prop :=
  (∀ m, Prob (p m) ∧ 0 < TC (p m)) ∧
    Tendsto (fun m => TC (recomb w (p m)) / TC (p m)) atTop (𝓝 (coef w univ))

theorem Sharpens.comp {p : ℕ → (∀ i, Y i) → ℝ} (h : Sharpens w p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : Sharpens w (p ∘ φ) :=
  ⟨fun m => h.1 (φ m),h.2.comp hφ.tendsto_atTop⟩

theorem prob_limit {p : ℕ → (∀ i, Y i) → ℝ} (h : ∀ m, Prob (p m))
    (t : Tendsto p atTop (𝓝 ρ)) : Prob ρ := by
  have at' (y : ∀ i, Y i) : Tendsto (fun m => p m y) atTop (𝓝 (ρ y)) :=
    (continuous_apply y).continuousAt.tendsto.comp t
  refine ⟨fun y => ge_of_tendsto' (at' y) fun m => (h m).nn y,?_⟩
  have s : Tendsto (fun m => ∑ y, p m y) atTop (𝓝 (∑ y, ρ y)) :=
    tendsto_finsetSum _ fun y _ => at' y
  simp only [(h _).sum] at s
  exact (tendsto_nhds_unique tendsto_const_nhds s).symm

/-- Every limit of a sharp sequence is a product law. -/
theorem sharp_limit (hw : Prob w) (c0 : 0 < coef w univ) (c1 : coef w univ < 1)
    {p : ℕ → (∀ i, Y i) → ℝ} (h : Sharpens w p) (t : Tendsto p atTop (𝓝 ρ)) :
    Prob ρ ∧ prodLaw ρ = ρ := by
  have hρ := prob_limit (fun m => (h.1 m).1) t
  refine ⟨hρ,tc_zero hρ ?_⟩
  have T : Tendsto (fun m => TC (p m)) atTop (𝓝 (TC ρ)) := by
    rw [tc_corr hρ]
    exact ((cont_corr.tendsto ρ).comp t).congr fun m => (tc_corr (h.1 m).1).symm
  have R : Tendsto (fun m => TC (recomb w (p m))) atTop (𝓝 (TC (recomb w ρ))) := by
    rw [tc_corr (prob_recomb hw hρ)]
    exact (((cont_corr.comp (cont_recomb w)).tendsto ρ).comp t).congr fun m =>
      (tc_corr (prob_recomb hw (h.1 m).1)).symm
  have J : Tendsto (fun m => hiddenCost w (p m)) atTop (𝓝 (hiddenCost w ρ)) := by
    rw [hidden_veil hw hρ]
    exact (((cont_veil w).tendsto ρ).comp t).congr fun m => (hidden_veil hw (h.1 m).1).symm
  have R' : Tendsto (fun m => TC (recomb w (p m))) atTop (𝓝 (coef w univ * TC ρ)) :=
    (h.2.mul T).congr fun m => div_mul_cancel₀ _ (h.1 m).2.ne'
  have same := tendsto_nhds_unique R R'
  have b (m : ℕ) : hiddenCost w (p m) ≤ coef w univ * TC (p m) - TC (recomb w (p m)) := by
    linarith [balance_le hw (h.1 m).1]
  have z := le_of_tendsto_of_tendsto' J ((T.const_mul (coef w univ)).sub R) b
  rw [same,sub_self] at z
  have out := hidden_zero hw c1 hρ (le_antisymm z (hidden_nonneg hw hρ))
  rw [same] at out
  exact (mul_eq_zero.mp out).resolve_left c0.ne'

/-- Strictly between zero and one the coefficient is not attained. -/
theorem not_attained (hw : Prob w) (c0 : 0 < coef w univ) (c1 : coef w univ < 1)
    (hp : Prob p) (pos : 0 < TC p) : TC (recomb w p) < coef w univ * TC p := by
  refine lt_of_le_of_ne (contract hw hp) fun e => ?_
  have h : Sharpens w fun _ : ℕ => p := by
    refine ⟨fun _ => ⟨hp,pos⟩,?_⟩
    change Tendsto (fun _ : ℕ => TC (recomb w p) / TC p) _ _
    rw [e,mul_div_cancel_right₀ _ pos.ne']
    exact tendsto_const_nhds
  exact pos.ne' (tc_product (sharp_limit hw c0 c1 h tendsto_const_nhds).2)

theorem floor_tag {D : Finset V} {ε : ℝ} (h : ∀ i ∉ D, ∀ a, ε ≤ site p i a) :
    Floor (tag p) D ε := by
  classical
  intro i hi z pos
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  have e : z i = x i := by
    by_contra no
    exact hx (if_neg fun f => no (f i (mem_singleton_self i)))
  have r : x ∈ Set.range (labeled (Y := Y)) := by
    by_contra no
    apply hx
    rw [tag_off p no]
    simp
  obtain ⟨y,rfl⟩ := r
  have c : cyl (tag p) {i} z = cyl (tag p) {i} (labeled y) := by
    unfold cyl
    refine sum_congr rfl fun u _ => ?_
    have : (∀ j ∈ ({i} : Finset V), z j = u j) ↔ ∀ j ∈ ({i} : Finset V), labeled y j = u j := by
      simp only [mem_singleton,forall_eq,e]
    by_cases k : ∀ j ∈ ({i} : Finset V), z j = u j
    · rw [if_pos k,if_pos (this.mp k)]
    · rw [if_neg k,if_neg fun f => k (this.mpr f)]
  rw [c,cyl_tag,marg_single]
  exact h i (mem_compl.mp hi) _

/-- Lemma 4 for word laws. -/
theorem site_quantitative (hw : Prob w) (c1 : coef w univ < 1) (hp : Prob p) (D : Finset V)
    {ε : ℝ} (lo : 0 < ε) (hi : ε ≤ 1) (floor : ∀ i ∉ D, ∀ a, ε ≤ site p i a) :
    TC (recomb w p) ≤ coef w D * onSet D (ent p) +
      coefficient (lawOn w hw) V ε * hiddenCost w p := by
  have h := quantitative D (lawOn w hw) (fun P => rep P.1) (lawOn p hp) (letters p) c1
    (controls_coef hw) (local_coef hw D) lo hi (by rw [array_letters hp]; exact floor_tag floor)
  rwa [out_law hw hp,array_letters hp,cost_tag hw hp,← ent_law hp,
    ← tc_total (prob_recomb hw hp)] at h

theorem onSet_le (hp : Prob p) (D : Finset V) : onSet D (ent p) ≤ TC p := by
  rw [tc_total hp,ent_law hp]
  exact subset_total D _ _

theorem coefficient_nonneg (hw : Prob w) {ε : ℝ} (lo : 0 < ε) (hi : ε ≤ 1) :
    0 ≤ coefficient (lawOn w hw) V ε := by
  have := log_nonneg ((one_le_inv₀ lo).mpr hi)
  unfold coefficient
  positivity

/-- A limit misses a letter at every site of some maximizing set. -/
theorem limit_missing (hw : Prob w) (c0 : 0 < coef w univ) (c1 : coef w univ < 1)
    {p : ℕ → (∀ i, Y i) → ℝ} (h : Sharpens w p) (t : Tendsto p atTop (𝓝 ρ)) :
    ∃ S : Finset V, 2 ≤ S.card ∧ price w S = coef w univ ∧ ∀ i ∈ S, ∃ a, site ρ i a = 0 := by
  classical
  have hρ := prob_limit (fun m => (h.1 m).1) t
  let D := univ.filter fun i => ∃ a, site ρ i a = 0
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ∀ a, i ∉ D → ε < site ρ i a := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    by_cases hi : i ∈ D
    · exact Eventually.of_forall fun _ no => (no hi).elim
    · have pos : 0 < site ρ i a := lt_of_le_of_ne ((prob_site hρ i).nn a)
        fun e => hi (mem_filter.mpr ⟨mem_univ i,a,e.symm⟩)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds pos)] with ε hε _
      exact hε
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
  have pos' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,floor,hi,lo⟩ := (ev.and (small.and pos')).exists
  have late : ∀ᶠ m in atTop, ∀ i, ∀ a, i ∉ D → ε ≤ site (p m) i a := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    by_cases hi : i ∈ D
    · exact Eventually.of_forall fun _ no => (no hi).elim
    · filter_upwards [(((cont_site i a).tendsto ρ).comp t).eventually_const_lt (floor i a hi)]
        with m hm _
      exact hm.le
  let K := coefficient (lawOn w hw) V ε
  have hK : 0 ≤ K := coefficient_nonneg hw lo hi
  have bound : ∀ᶠ m in atTop, TC (recomb w (p m)) / TC (p m) ≤
      coef w D + K * (coef w univ - TC (recomb w (p m)) / TC (p m)) := by
    filter_upwards [late] with m hm
    obtain ⟨hp,pos⟩ := h.1 m
    have q := site_quantitative hw c1 hp D lo hi fun i no a => hm i a no
    have o := mul_le_mul_of_nonneg_left (onSet_le hp D) (coef_nonneg hw D)
    have j := mul_le_mul_of_nonneg_left (balance_le hw hp) hK
    rw [div_le_iff₀ pos]
    have e : (coef w D + K * (coef w univ - TC (recomb w (p m)) / TC (p m))) * TC (p m) =
        coef w D * TC (p m) + K * (coef w univ * TC (p m) - TC (recomb w (p m))) := by
      field_simp
    rw [e]
    change _ ≤ _ + K * _ at q
    linarith
  have lim := le_of_tendsto_of_tendsto h.2
    (tendsto_const_nhds.add ((tendsto_const_nhds.sub h.2).const_mul K)) bound
  rw [sub_self,mul_zero,add_zero] at lim
  have big : 2 ≤ D.card := by
    by_contra no
    have none : ¬ (tests D).Nonempty := by
      rintro ⟨S,hS⟩
      have s := mem_tests.mp hS
      exact no (s.2.trans (card_le_card s.1))
    rw [show coef w D = 0 by rw [coef,dif_neg none]] at lim
    linarith
  obtain ⟨S,sub,hS,e⟩ := coef_attained (w := w) big
  refine ⟨S,hS,le_antisymm (price_le (subset_univ S) hS) (lim.trans e.ge),fun i hi => ?_⟩
  exact (mem_filter.mp (sub hi)).2

/-- Near a product law with missing letters on a maximizing set there are
strictly positive inputs with ratio close to the coefficient. -/
theorem reach (hw : Prob w) (hρ : Prob ρ) (prod : prodLaw ρ = ρ) {S : Finset V}
    (hS : 2 ≤ S.card) (top : price w S = coef w univ) (miss : ∀ i ∈ S, ∃ a, site ρ i a = 0)
    {r : ℝ} (hr : r < coef w univ) {U : Set ((∀ i, Y i) → ℝ)} (hU : U ∈ 𝓝 ρ) :
    ∃ q ∈ U, (∀ y, 0 < q y) ∧ Prob q ∧ 0 < TC q ∧ r < TC (recomb w q) / TC q := by
  classical
  have full (i : V) : Nonempty (Y i) := letter_exists (prob_site hρ i)
  choose! α hα using miss
  let a (i : V) := site ρ i
  let b (i : V) : Y i → ℝ := if i ∈ S then atom (α i) else site ρ i
  have ha (i : V) : Prob (a i) := prob_site hρ i
  have hb (i : V) : Prob (b i) := by
    change Prob (if i ∈ S then atom (α i) else site ρ i)
    split_ifs
    · exact prob_atom _
    · exact prob_site hρ i
  have apart : ∀ i ∈ S, ∀ x, a i x = 0 ∨ b i x = 0 := by
    intro i hi x
    by_cases h : x = α i
    · exact .inl (h ▸ hα i hi)
    · right
      change (if i ∈ S then atom (α i) else site ρ i) x = 0
      rw [if_pos hi]
      exact atom_off h
  rw [← top] at hr
  obtain ⟨η,pos,near⟩ := near_price hw hS ha hb apart hr
  let A (y : ∀ i, Y i) : ℝ := ∏ i, if i ∈ S then b i (y i) else a i (y i)
  let path (u : ℝ) (y : ∀ i, Y i) : ℝ := u * A y + (1 - u) * ρ y
  have val (u : ℝ) (lo : 0 < u) (hi : u < 1) : bitWords S u lo hi a b = path u := by
    funext y
    rw [bitWords_value]
    have : ∏ i, a i (y i) = ρ y := by
      rw [← congrFun prod y,prodLaw_product]
      rfl
    rw [this]
  have t : Tendsto path (𝓝[>] 0) (𝓝 ρ) := by
    have c : Continuous path := continuous_pi fun y => by
      change Continuous fun u : ℝ => u * A y + (1 - u) * ρ y
      fun_prop
    have z : path 0 = ρ := by
      funext y
      simp [path]
    have := c.tendsto 0
    rw [z] at this
    exact this.mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), U ∈ 𝓝 (path u) := t.eventually (eventually_mem_nhds_iff.mpr hU)
  have e2 : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have e3 : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have e4 : ∀ᶠ u : ℝ in 𝓝[>] 0, u < η := nhdsWithin_le_nhds (Iio_mem_nhds pos)
  obtain ⟨u,h1,lo,hi,h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  rw [← val u lo hi] at h1
  exact positive_near hw (bitWords_prob S lo hi ha hb) (bitWords_pos hS ha hb apart lo hi)
    (near u lo hi h4) h1

theorem reach_sequence (hw : Prob w) (hρ : Prob ρ) (prod : prodLaw ρ = ρ) {S : Finset V}
    (hS : 2 ≤ S.card) (top : price w S = coef w univ) (miss : ∀ i ∈ S, ∃ a, site ρ i a = 0) :
    ∃ p : ℕ → (∀ i, Y i) → ℝ, (∀ m y, 0 < p m y) ∧ Sharpens w p ∧ Tendsto p atTop (𝓝 ρ) := by
  have step (m : ℕ) := reach hw hρ prod hS top miss
    (sub_lt_self (coef w univ) (Nat.one_div_pos_of_nat (α := ℝ) (n := m)))
    (Metric.ball_mem_nhds ρ (Nat.one_div_pos_of_nat (α := ℝ) (n := m)))
  choose q near pos hq tc ratio using step
  refine ⟨q,pos,⟨fun m => ⟨hq m,tc m⟩,?_⟩,?_⟩
  · have l : Tendsto (fun m : ℕ => coef w univ - 1 / ((m : ℝ) + 1)) atTop (𝓝 (coef w univ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun m => (ratio m).le) fun m => ratio_le hw (hq m) (tc m)
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => (near m).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Theorem 3, first part. -/
theorem limit_iff (hw : Prob w) (c0 : 0 < coef w univ) (c1 : coef w univ < 1)
    (hρ : Prob ρ) (prod : prodLaw ρ = ρ) :
    (∃ p : ℕ → (∀ i, Y i) → ℝ, Sharpens w p ∧ Tendsto p atTop (𝓝 ρ)) ↔
      ∃ S : Finset V, 2 ≤ S.card ∧ price w S = coef w univ ∧ ∀ i ∈ S, ∃ a, site ρ i a = 0 := by
  constructor
  · rintro ⟨p,h,t⟩
    exact limit_missing hw c0 c1 h t
  · rintro ⟨S,hS,top,miss⟩
    obtain ⟨p,_,h⟩ := reach_sequence hw hρ prod hS top miss
    exact ⟨p,h⟩

/-- The same limits are reached with strictly positive inputs. -/
theorem positive_limit_iff (hw : Prob w) (c0 : 0 < coef w univ) (c1 : coef w univ < 1)
    (hρ : Prob ρ) (prod : prodLaw ρ = ρ) :
    (∃ p : ℕ → (∀ i, Y i) → ℝ, (∀ m y, 0 < p m y) ∧ Sharpens w p ∧ Tendsto p atTop (𝓝 ρ)) ↔
      ∃ S : Finset V, 2 ≤ S.card ∧ price w S = coef w univ ∧ ∀ i ∈ S, ∃ a, site ρ i a = 0 := by
  constructor
  · rintro ⟨p,_,h,t⟩
    exact limit_missing hw c0 c1 h t
  · rintro ⟨S,hS,top,miss⟩
    exact reach_sequence hw hρ prod hS top miss

end Recomb
#print axioms Recomb.tc_zero
#print axioms Recomb.hidden_zero
#print axioms Recomb.sharp_limit
#print axioms Recomb.not_attained
#print axioms Recomb.site_quantitative
#print axioms Recomb.limit_missing
#print axioms Recomb.reach
#print axioms Recomb.limit_iff
#print axioms Recomb.positive_limit_iff
