import Coefficient

/-! Joint laws of sites with their own finite alphabets, the update that copies
the blocks of a hidden partition, and its total correlation. Site tags carry
these laws to the common alphabet of the earlier modules. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Real
namespace Recomb
variable {V : Type} [Fintype V] [DecidableEq V] {Y : V → Type} [∀ i, Fintype (Y i)]

open scoped Classical in
/-- Mass of the words agreeing with `y` on `S`. -/
def marg (p : (∀ i, Y i) → ℝ) (S : Finset V) (y : ∀ i, Y i) : ℝ :=
  ∑ x, if ∀ i ∈ S, y i = x i then p x else 0

/-- Product of the single-site marginals. -/
def prodLaw (p : (∀ i, Y i) → ℝ) (y : ∀ i, Y i) : ℝ := ∏ i, marg p {i} y

/-- Total correlation. -/
def TC (p : (∀ i, Y i) → ℝ) : ℝ := KL p (prodLaw p)

/-- Independent copies on the blocks of a fixed partition. -/
def splitLaw (P : Partition V) (p : (∀ i, Y i) → ℝ) (y : ∀ i, Y i) : ℝ :=
  ∏ B ∈ P.parts, marg p B y

/-- The update with the partition forgotten. -/
def recomb (w : Partition V → ℝ) (p : (∀ i, Y i) → ℝ) (y : ∀ i, Y i) : ℝ :=
  ∑ P, w P * splitLaw P p y

/-- Mutual information between the partition and the output. -/
def hiddenCost (w : Partition V → ℝ) (p : (∀ i, Y i) → ℝ) : ℝ :=
  ∑ P, w P * KL (splitLaw P p) (recomb w p)

/-- Entropy of the sites in `S`. -/
def ent (p : (∀ i, Y i) → ℝ) (S : Finset V) : ℝ := ∑ y, p y * -log (marg p S y)

/-- A word with its site tags. -/
def labeled (y : ∀ i, Y i) (i : V) : Σ i, Y i := ⟨i,y i⟩

theorem labeled_inj : Function.Injective (labeled (Y := Y)) := fun _ _ h =>
  funext fun i => eq_of_heq (Sigma.mk.inj (congrFun h i)).2

theorem tagged_agree (S : Finset V) (x y : ∀ i, Y i) :
    (∀ i ∈ S, labeled y i = labeled x i) ↔ ∀ i ∈ S, y i = x i := by
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  simp [labeled]

def tag (p : (∀ i, Y i) → ℝ) : (V → Σ i, Y i) → ℝ := push labeled p

variable (p q : (∀ i, Y i) → ℝ)

theorem tag_at (y : ∀ i, Y i) : tag p (labeled y) = p y := by
  classical
  simp only [tag,push,labeled_inj.eq_iff]
  simp

theorem tag_off {z : V → Σ i, Y i} (h : z ∉ Set.range (labeled (Y := Y))) : tag p z = 0 := by
  classical
  unfold tag push
  exact sum_eq_zero fun y _ => if_neg fun e => h ⟨y,e⟩

theorem range_iff (z : V → Σ i, Y i) :
    z ∈ Set.range (labeled (Y := Y)) ↔ ∀ i, (z i).1 = i := by
  constructor
  · rintro ⟨y,rfl⟩ _
    rfl
  · intro h
    exact ⟨fun i => (h i) ▸ (z i).2,funext fun i => Sigma.ext (h i).symm (by simp [labeled])⟩

theorem sum_range {g : (V → Σ i, Y i) → ℝ} (h : ∀ z, z ∉ Set.range (labeled (Y := Y)) → g z = 0) :
    ∑ z, g z = ∑ y : ∀ i, Y i, g (labeled y) :=
  (Fintype.sum_of_injective labeled labeled_inj _ g h fun _ => rfl).symm

theorem cyl_tag (S : Finset V) (y : ∀ i, Y i) : cyl (tag p) S (labeled y) = marg p S y := by
  classical
  unfold cyl marg
  rw [sum_range fun z hz => by rw [tag_off p hz,ite_self]]
  exact sum_congr rfl fun x _ => by
    simp only [tagged_agree,tag_at]

theorem cyl_off {S : Finset V} {z : V → Σ i, Y i} {i : V} (hi : i ∈ S) (h : (z i).1 ≠ i) :
    cyl (tag p) S z = 0 := by
  classical
  unfold cyl
  refine sum_eq_zero fun x _ => ?_
  split_ifs with e
  · refine tag_off p fun r => h ?_
    rw [e i hi]
    exact (range_iff x).mp r i
  · rfl

variable {p q}

theorem prob_tag (hp : Prob p) : Prob (tag p) := prob_push hp _

theorem kl_tag : KL (tag p) (tag q) = KL p q := by
  unfold KL
  rw [sum_range fun z hz => by rw [tag_off p hz,zero_mul]]
  simp only [tag_at]

theorem block_tag (hp : Prob p) (P : Partition V) :
    blockLaw (rep P) (tag p) = tag (splitLaw P p) := by
  funext z
  rw [occupied_product (prob_tag hp),prod_rep P fun B => cyl (tag p) B z]
  by_cases h : z ∈ Set.range (labeled (Y := Y))
  · obtain ⟨y,rfl⟩ := h
    rw [tag_at]
    exact prod_congr rfl fun B _ => cyl_tag p B y
  · rw [tag_off _ h]
    rw [range_iff] at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (P.part_mem.mpr (mem_univ i)) (cyl_off p (P.mem_part (mem_univ i)) hi)

variable {w : Partition V → ℝ}

theorem averaged_tag (hw : Prob w) (hp : Prob p) :
    averaged (lawOn w hw) (fun P => rep P.1) (tag p) = tag (recomb w p) := by
  funext z
  unfold averaged
  simp only [block_tag hp]
  refine (sum_pos_part hw.nn fun P => tag (splitLaw P p) z).trans ?_
  by_cases h : z ∈ Set.range (labeled (Y := Y))
  · obtain ⟨y,rfl⟩ := h
    simp only [tag_at]
    rfl
  · simp only [tag_off _ h,mul_zero,sum_const_zero]

theorem cost_tag (hw : Prob w) (hp : Prob p) :
    cost (lawOn w hw) (fun P => rep P.1) (tag p) = hiddenCost w p := by
  unfold cost
  simp only [averaged_tag hw hp,block_tag hp,kl_tag]
  exact sum_pos_part hw.nn fun P => KL (splitLaw P p) (recomb w p)

theorem entropy_tag (S : Finset V) : entropy (tag p) S = ent p S := by
  unfold entropy ent
  rw [sum_range fun z hz => by rw [tag_off p hz,zero_mul]]
  simp only [tag_at,cyl_tag]

/-- The sample space of a word law, with the letters as observations. -/
def letters (p : (∀ i, Y i) → ℝ) (i : V) (u : {y // 0 < p y}) : Σ i, Y i := labeled u.1 i

theorem array_letters (hp : Prob p) : array (lawOn p hp) (letters p) = tag p := by
  classical
  funext z
  unfold array push tag push
  refine Eq.trans ?_ ((sum_pos_part hp.nn fun y => if labeled y = z then 1 else 0).trans ?_)
  · refine sum_congr rfl fun u _ => ?_
    by_cases h : labeled u.1 = z
    · rw [if_pos h,mul_one]
      exact if_pos h
    · rw [if_neg h,mul_zero]
      exact if_neg h
  · refine sum_congr rfl fun y _ => ?_
    by_cases h : labeled y = z
    · rw [if_pos h,if_pos h,mul_one]
    · rw [if_neg h,if_neg h,mul_zero]

theorem ent_law (hp : Prob p) : ent p = (lawOn p hp).H (letters p) := by
  rw [← array_ent,array_letters hp]
  exact funext fun S => (entropy_tag S).symm

theorem out_law (hw : Prob w) (hp : Prob p) :
    out (lawOn w hw) (fun P => rep P.1) (lawOn p hp) (letters p) = ent (recomb w p) := by
  rw [← array_out,array_letters hp,averaged_tag hw hp]
  exact funext entropy_tag

end Recomb
#print axioms Recomb.cyl_tag
#print axioms Recomb.block_tag
#print axioms Recomb.averaged_tag
#print axioms Recomb.cost_tag
#print axioms Recomb.ent_law
#print axioms Recomb.out_law
