import Reduce
import Balance

/-! Partial traces on word matrices. A partial trace and a marginal are both sums
in which some letters are fixed and the others carry a weight. The product over
the blocks of a partition is compatible with every such sum. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
namespace Recomb.Quantum
variable {V : Type} [Fintype V] [DecidableEq V]

section weighted
variable {Z : V → Type} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)] {𝕜 : Type} [CommSemiring 𝕜]

/-- Weight of a letter, fixed on `S` and equal to `τ` elsewhere. -/
def wt (τ : ∀ i, Z i → 𝕜) (S : Finset V) (i : V) (t a : Z i) : 𝕜 :=
  if i ∈ S then (if a = t then 1 else 0) else τ i a

def pick (τ : ∀ i, Z i → 𝕜) (F : (∀ i, Z i) → 𝕜) (S : Finset V) (z : ∀ i, Z i) : 𝕜 :=
  ∑ u : ∀ i, Z i, F u * ∏ i, wt τ S i (z i) (u i)

theorem wt_meet (τ : ∀ i, Z i → 𝕜) (P : Partition V) (S : Finset V) (i : V) (t : Z i)
    (v : P.parts → Z i) : ∑ a, (∏ B, wt τ B.1 i a (v B)) * wt τ S i t a =
      ∏ B, wt τ (S ∩ B.1) i t (v B) := by
  have mem := P.mem_part (mem_univ i)
  let b : P.parts := ⟨P.part i,P.part_mem.mpr (mem_univ i)⟩
  have off (B : P.parts) (h : B ∈ univ.erase b) : i ∉ B.1 := fun hi =>
    (mem_erase.mp h).1 (Subtype.ext (P.part_eq_of_mem B.2 hi).symm)
  let R := ∏ B ∈ univ.erase b, τ i (v B)
  have l (a : Z i) : (∏ B, wt τ B.1 i a (v B)) * wt τ S i t a =
      if v b = a then R * wt τ S i t a else 0 := by
    rw [← mul_prod_erase univ _ (mem_univ b),wt,if_pos mem]
    have : ∏ B ∈ univ.erase b, wt τ B.1 i a (v B) = R :=
      prod_congr rfl fun B h => if_neg (off B h)
    rw [this]
    split_ifs <;> simp
  have r : ∏ B ∈ univ.erase b, wt τ (S ∩ B.1) i t (v B) = R :=
    prod_congr rfl fun B h => if_neg fun g => off B h (mem_inter.mp g).2
  simp only [l]
  rw [sum_ite_eq,if_pos (mem_univ _),← mul_prod_erase univ _ (mem_univ b),r,mul_comm]
  congr 1
  unfold wt
  simp only [mem_inter,mem,and_true,b]

theorem expand (P : Partition V) (G : Finset V → (∀ i, Z i) → 𝕜) :
    ∏ B ∈ P.parts, ∑ u, G B u = ∑ v : P.parts → ∀ i, Z i, ∏ B, G B.1 (v B) := by
  rw [← prod_coe_sort,Fintype.prod_sum]

theorem pick_split (τ : ∀ i, Z i → 𝕜) (F : (∀ i, Z i) → 𝕜) (P : Partition V) (S : Finset V)
    (z : ∀ i, Z i) : pick τ (fun u => ∏ B ∈ P.parts, pick τ F B u) S z =
      ∏ B ∈ P.parts, pick τ F (S ∩ B) z := by
  unfold pick
  simp only [expand P fun B v => F v * ∏ i, wt τ (S ∩ B) i (z i) (v i)]
  have e (u : ∀ i, Z i) : (∏ B ∈ P.parts, ∑ v, F v * ∏ i, wt τ B i (u i) (v i)) *
      ∏ i, wt τ S i (z i) (u i) = ∑ v : P.parts → ∀ i, Z i, (∏ B, F (v B)) *
        ∏ i, ((∏ B, wt τ B.1 i (u i) (v B i)) * wt τ S i (z i) (u i)) := by
    rw [expand P fun B v => F v * ∏ i, wt τ B i (u i) (v i),sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [prod_mul_distrib,prod_mul_distrib,mul_assoc,prod_comm]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_sum,prod_mul_distrib,← Fintype.prod_sum fun i a =>
    (∏ B, wt τ B.1 i a (v B i)) * wt τ S i (z i) a]
  simp only [wt_meet τ P S _ _ fun B => v B _]
  rw [prod_comm]

/-- Words as families of block words. -/
def blocks (P : Partition V) : (∀ i, Z i) ≃ ∀ B : P.parts, Part Z B.1 where
  toFun k B i := k i
  invFun f i := f ⟨P.part i,P.part_mem.mpr (mem_univ i)⟩ ⟨i,P.mem_part (mem_univ i)⟩
  left_inv _ := rfl
  right_inv f := by
    funext ⟨B,hB⟩ ⟨i,hi⟩
    have e := P.part_eq_of_mem hB hi
    subst e
    rfl

theorem sum_blocks (P : Partition V) (g : ∀ B : P.parts, Part Z B.1 → 𝕜) :
    ∑ k : ∀ i, Z i, ∏ B, g B (fun i => k i) = ∏ B, ∑ a, g B a := by
  rw [Fintype.prod_sum]
  exact (blocks P).sum_comp fun f => ∏ B, g B (f B)

end weighted

variable {Y : V → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

/-- The reduced matrix of the sites in `S`, all other sites traced out. -/
def reduced (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (S : Finset V) :
    Matrix (Part Y S) (Part Y S) ℂ :=
  fun x y => ∑ z : Rest Y S, r (glue S x z) (glue S y z)

/-- The tensor product over the blocks of the reduced matrices. -/
def splitState (P : Partition V) (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) :
    Matrix (∀ i, Y i) (∀ i, Y i) ℂ :=
  fun x y => ∏ B ∈ P.parts, reduced r B (fun i => x i) (fun i => y i)

/-- The update of a matrix with the partition forgotten. -/
def recombState (w : Partition V → ℝ) (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) :
    Matrix (∀ i, Y i) (∀ i, Y i) ℂ := ∑ P, (w P : ℂ) • splitState P r

/-- Entries of a reduced matrix at words. -/
def entry (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (S : Finset V) (x y : ∀ i, Y i) : ℂ :=
  reduced r S (fun i => x i) (fun i => y i)

def same (i : V) (a : Y i × Y i) : ℂ := if a.1 = a.2 then 1 else 0

theorem glue_on (S : Finset V) (x : Part Y S) (z : Rest Y S) {i : V} (h : i ∈ S) :
    glue S x z i = x ⟨i,h⟩ := dif_pos h

theorem glue_off (S : Finset V) (x : Part Y S) (z : Rest Y S) {i : V} (h : i ∉ S) :
    glue S x z i = z ⟨i,h⟩ := dif_neg h

theorem entry_pick (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (S : Finset V) (x y : ∀ i, Y i) :
    entry r S x y = pick same (fun u : ∀ i, Y i × Y i => r (fun i => (u i).1) fun i => (u i).2) S
      fun i => (x i,y i) := by
  let e (z : Rest Y S) (i : V) : Y i × Y i :=
    (glue S (fun i => x i) z i,glue S (fun i => y i) z i)
  have inj : Function.Injective e := by
    intro z z' h
    funext i
    have := congrArg Prod.fst (congrFun h i)
    simpa only [e,glue_off S _ _ i.2] using this
  refine Fintype.sum_of_injective e inj _ _ (fun u hu => ?_) fun z => ?_
  · refine mul_eq_zero_of_right _ ?_
    by_contra ne
    have all := prod_ne_zero_iff.mp ne
    refine hu ⟨fun i => (u i).1,funext fun i => ?_⟩
    have a := all i (mem_univ i)
    unfold wt same at a
    by_cases h : i ∈ S
    · rw [if_pos h] at a
      have b : u i = (x i,y i) := by
        by_contra c
        exact a (if_neg c)
      rw [b]
      simp only [e,glue_on S _ _ h]
    · rw [if_neg h] at a
      have b : (u i).1 = (u i).2 := by
        by_contra c
        exact a (if_neg c)
      simp only [e,glue_off S _ _ h]
      exact Prod.ext rfl b
  · have one : ∏ i, wt same S i (x i,y i) (e z i) = 1 := by
      refine prod_eq_one fun i _ => ?_
      unfold wt same
      by_cases h : i ∈ S
      · rw [if_pos h]
        exact if_pos (by simp only [e,glue_on S _ _ h])
      · rw [if_neg h]
        exact if_pos (by simp only [e,glue_off S _ _ h])
    rw [one,mul_one]

theorem split_entry (P : Partition V) (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (x y : ∀ i, Y i) :
    splitState P r x y = ∏ B ∈ P.parts, entry r B x y := rfl

/-- Partial traces of a product over blocks. -/
theorem entry_split (P : Partition V) (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (S : Finset V)
    (x y : ∀ i, Y i) :
    entry (splitState P r) S x y = ∏ B ∈ P.parts, entry r (S ∩ B) x y := by
  rw [entry_pick]
  simp only [split_entry,entry_pick]
  exact pick_split same _ P S _

theorem entry_mix (w : Partition V → ℝ) (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (S : Finset V)
    (x y : ∀ i, Y i) : entry (recombState w r) S x y =
      ∑ P, (w P : ℂ) * ∏ B ∈ P.parts, entry r (S ∩ B) x y := by
  simp only [← entry_split]
  unfold entry reduced recombState
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]

theorem glue_empty (x : Part Y (∅ : Finset V)) (z : Rest Y ∅) : glue ∅ x z = fun i =>
    z ⟨i,notMem_empty i⟩ := funext fun i => glue_off ∅ x z (notMem_empty i)

theorem entry_empty (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (x y : ∀ i, Y i) :
    entry r ∅ x y = trace r := by
  let e : Rest Y ∅ ≃ (∀ i, Y i) :=
    { toFun := fun z i => z ⟨i,notMem_empty i⟩
      invFun := fun y i => y i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold entry reduced
  simp only [glue_empty]
  exact e.sum_comp fun y => r y y

theorem entry_univ (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (x y : ∀ i, Y i) :
    entry r univ x y = r x y := by
  have u : Unique (Rest Y (univ : Finset V)) :=
    { default := fun i => absurd (mem_univ i.1) i.2
      uniq := fun z => funext fun i => absurd (mem_univ i.1) i.2 }
  unfold entry reduced
  rw [Fintype.sum_unique]
  congr 1 <;> exact funext fun i => glue_on univ _ _ (mem_univ i)

/-- Reduced matrices agree when their entries at words agree. -/
theorem reduced_ext [Nonempty (∀ i, Y i)] {r s : Matrix (∀ i, Y i) (∀ i, Y i) ℂ} {S : Finset V}
    (h : ∀ x y, entry r S x y = entry s S x y) : reduced r S = reduced s S := by
  obtain ⟨d⟩ := ‹Nonempty (∀ i, Y i)›
  ext x y
  have k := h (glue S x fun i => d i) (glue S y fun i => d i)
  have e (x : Part Y S) : (fun i : {i // i ∈ S} => glue S x (fun i => d i) i) = x :=
    funext fun i => glue_on S _ _ i.2
  unfold entry at k
  rwa [e,e] at k

theorem trace_reduced (r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ) (S : Finset V) :
    trace (reduced r S) = trace r := by
  have h := (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) Y).symm.sum_comp fun k => r k k
  rw [Fintype.sum_prod_type] at h
  exact h

theorem reduced_pos {r : Matrix (∀ i, Y i) (∀ i, Y i) ℂ} (h : r.PosSemidef) (S : Finset V) :
    (reduced r S).PosSemidef := by
  have e : reduced r S = ∑ z : Rest Y S,
      r.submatrix (fun x => glue S x z) (fun x => glue S x z) := by
    ext x y
    simp [reduced,Matrix.sum_apply]
  rw [e]
  exact posSemidef_sum _ fun z _ => h.submatrix _

end Recomb.Quantum
#print axioms Recomb.Quantum.pick_split
#print axioms Recomb.Quantum.sum_blocks
#print axioms Recomb.Quantum.entry_pick
#print axioms Recomb.Quantum.entry_split
#print axioms Recomb.Quantum.entry_mix
