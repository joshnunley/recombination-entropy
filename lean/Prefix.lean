import Relabel

/-! Every partial common refinement again uses only card V parents,
even if the supplied labels were more numerous. -/
noncomputable section
open Finset Real
namespace Recomb
variable {I V Y : Type} (f : I → V → V)

def prefixMap (T : Finset I) (i : V) :=
  Classical.choose (show ∃ k, ∀ r ∈ T, f r k = f r i from ⟨i,fun _ _ => rfl⟩)

theorem pref_eq (T : Finset I) (i j : V) :
    prefixMap f T i = prefixMap f T j ↔ ∀ r ∈ T, f r i = f r j := by
  have spec (i : V) : ∀ r ∈ T, f r (prefixMap f T i) = f r i :=
    Classical.choose_spec (show ∃ k, ∀ r ∈ T, f r k = f r i from ⟨i,fun _ _ => rfl⟩)
  constructor
  · intro h r hr
    exact (spec i r hr).symm.trans ((congrArg (f r) h).trans (spec j r hr))
  intro h
  have e : (fun k => ∀ r ∈ T, f r k = f r i) = (fun k => ∀ r ∈ T, f r k = f r j) := by
    ext k; exact forall_congr' fun r => forall_congr' fun hr => by rw [h r hr]
  have ch (a b : V → Prop) (ha : ∃ x, a x) (hb : ∃ x, b x) (eq : a = b) :
      Classical.choose ha = Classical.choose hb := by subst b; rfl
  exact ch _ _ _ _ e

variable [DecidableEq I] [DecidableEq V] [Fintype V] [Fintype Y] {Q : (V → Y) → ℝ}

theorem pref_insert (hQ : Prob Q) (T : Finset I) (r : I) :
    blockLaw (prefixMap f (insert r T)) Q = blockLaw (prefixMap f T) (blockLaw (f r) Q) := by
  rw [block_composition]
  apply relabel hQ
  intro x y
  simp only [pref_eq,forall_mem_insert,Prod.mk.injEq,and_comm]

theorem telescope (hQ : Prob Q) (T : Finset I) :
    HD Q (blockLaw (prefixMap f T) Q) ≤
      √(Fintype.card V:ℝ) * ∑ r ∈ T, HD Q (blockLaw (f r) Q) := by
  induction T using Finset.induction_on with
  | empty =>
    have e : blockLaw (prefixMap f ∅) Q = Q :=
      (relabel hQ _ (fun _ => ()) (by intros; simp [pref_eq])).trans (no_split _)
    simp [e,HD,H2]
  | @insert r T hr ih =>
    rw [pref_insert f hQ,sum_insert hr,mul_add,add_comm]
    refine le_trans (hd_triangle _ (blockLaw (prefixMap f T) Q) _) (add_le_add ih ?_)
    exact hd_lipschitz (gather (prefixMap f T)) hQ (prob_block _ hQ)

end Recomb
#print axioms Recomb.pref_eq
#print axioms Recomb.pref_insert
#print axioms Recomb.telescope
