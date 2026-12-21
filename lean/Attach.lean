import Stability

/-! Attach an independent common factor and keep coordinates outside D
from it. This cannot increase Hellinger distance. -/
noncomputable section
open Finset Real
namespace Recomb
variable {X : Type} [Fintype X] {p q r : X → ℝ}

def independent (p q : X → ℝ) (x : X × X) := p x.1 * q x.2

theorem prob_ind (hp : Prob p) (hq : Prob q) : Prob (independent p q) :=
  ⟨fun _ => mul_nonneg (hp.nn _) (hq.nn _),by
    simp [independent,Fintype.sum_prod_type,← mul_sum,hp.sum,hq.sum]⟩

theorem hd_ind (hp : Prob p) (hq : Prob q) (hr : Prob r) :
    HD (independent p r) (independent q r) = HD p q := by
  have e (i j : X) : (√(p i * r j) - √(q i * r j))^2 = (√(p i)-√(q i))^2 * r j := by
    rw [sqrt_mul (hp.nn i),sqrt_mul (hq.nn i),← sub_mul,mul_pow,sq_sqrt (hr.nn _)]
  simp only [HD,H2,Fintype.sum_prod_type,independent,e,← mul_sum,hr.sum,mul_one]

variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq V] (D : Finset V)
  {P Q : (V → Y) → ℝ}

def paste (u : (V → Y) × (V → Y)) (i : V) := if i ∈ D then u.1 i else u.2 i
def attachTo (P Q : (V → Y) → ℝ) := push (paste D) (independent P Q)

theorem attach_value (P Q : (V → Y) → ℝ) (y : V → Y) :
    attachTo D P Q y = cyl P D y * cyl Q Dᶜ y := by
  classical
  simp only [attachTo,push,Fintype.sum_prod_type,independent,cyl]
  rw [sum_mul]; simp only [mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  have e : paste D (v,w) = y ↔ (∀ i ∈ D, y i = v i) ∧ (∀ i ∈ Dᶜ, y i = w i) := by
    constructor
    · rintro rfl
      constructor <;> intro i hi <;> simp_all only [mem_compl,paste,ite_true,ite_false]
    · rintro ⟨a,b⟩
      ext i
      by_cases h : i ∈ D
      · simp [paste,h,a i h]
      · simp [paste,h,b i (mem_compl.mpr h)]
  simp only [e,ite_and,ite_mul,mul_ite,zero_mul,mul_zero]
  split_ifs <;> rfl

theorem prod_cyl (hp : Prob P) (y : V → Y) :
    cyl (blockLaw id P) D y = ∏ i ∈ D, cyl P {i} y := by
  rw [cyl_block]
  have pt (i : V) : part id i = {i} := by ext; simp [part]
  simp only [pt]
  symm
  calc
    _ = ∏ i ∈ D, cyl P (D ∩ {i}) y := prod_congr rfl fun i hi => by
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr hi)]
    _ = _ := prod_subset (subset_univ _) fun i _ hi => by
      rw [inter_singleton_of_notMem hi,cyl_empty hp]

theorem prod_fixed (hp : Prob P) :
    attachTo D (blockLaw id P) (blockLaw id P) = blockLaw id P := by
  funext y
  rw [attach_value,prod_cyl D hp,prod_cyl _ hp,prod_mul_prod_compl,
    ← prod_cyl univ hp,cyl_full]

theorem regular_hd (hp : Prob P) :
    HD P (attachTo D P (blockLaw id P)) ≤ 2 * HD P (blockLaw id P) := by
  have h := prob_block id hp
  have b := hd_push (prob_ind hp h) (prob_ind h h) (paste D)
  change HD (attachTo D P (blockLaw id P)) (attachTo D (blockLaw id P) (blockLaw id P)) ≤ _ at b
  rw [prod_fixed D hp,hd_ind hp h h,hd_symm] at b
  exact le_trans (hd_triangle _ (blockLaw id P) _) (by linarith)

end Recomb
#print axioms Recomb.prob_ind
#print axioms Recomb.hd_ind
#print axioms Recomb.attach_value
#print axioms Recomb.prod_cyl
#print axioms Recomb.prod_fixed
#print axioms Recomb.regular_hd
