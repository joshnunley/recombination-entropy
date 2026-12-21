import Lazy
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Sharp exponential envelope for the displayed finite continuous-time
profiles. This argument uses discrete subdivision and a right slope. -/
noncomputable section
open Finset Real Filter Topology
namespace Recomb
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq J] [DecidableEq V]
  {K : Law I} {f : I → V → J} {c : ℝ}

def FlowTest (K : Law I) (f : I → V → J) (a : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → Profile (fun A => exp ((chance K f A - 1) * t)) (exp (-a*t))

theorem flow_bound (h : Controls K f c) (hc : 0 ≤ c) : FlowTest K f (1-c) := by
  intro t ht S hs
  have law (x : ℝ) : Tendsto (fun n : ℕ => (1 + x * (t/n))^n) atTop (𝓝 (exp (x*t))) := by
    simpa only [mul_div_assoc] using tendsto_one_add_div_pow_exp (x*t)
  have e : -(1-c) = c-1 := by ring
  rw [e]
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum S.powerset
    (fun A _ => (law (chance K f A - 1)).const_mul (sign A)))
    ((law (c-1)).mul_const _) ?_
  have a : ∀ᶠ n : ℕ in atTop, t ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop t)
  filter_upwards [a,eventually_ge_atTop 1] with n hn hp
  have p : 0 < (n:ℝ) := by exact_mod_cast hp
  exact lazy_profile h hc (div_nonneg ht p.le) ((div_le_one p).mpr hn) n S hs

private theorem at_zero {F G : ℝ → ℝ} {u v : ℝ} (a : HasDerivAt F u 0)
    (b : HasDerivAt G v 0) (eq : F 0 = G 0) (e : ∀ t, 0 < t → F t ≤ G t) : u ≤ v := by
  refine le_of_tendsto_of_tendsto a.tendsto_slope_zero_right b.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : 0 < t := ht
  simp only [zero_add,eq,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (e _ p) le_rfl) (inv_nonneg.mpr p.le)

theorem flow_converse {a : ℝ} (h : FlowTest K f a) : Controls K f (1-a) := by
  intro S hs
  have hi : S.Nonempty := card_pos.mp (by omega)
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => exp (x*t)) x 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul x).exp
  have b := at_zero (HasDerivAt.fun_sum (u:=S.powerset)
    (fun A _ => (d (chance K f A - 1)).const_mul (sign A)))
    ((d (-a)).mul_const ((S.card:ℝ)-1)) (by simp [alt,hi])
    (fun t ht => h t ht.le S hs)
  simp only [mul_sub,mul_one,sum_sub_distrib,collision,alt,if_pos hi] at b
  linarith

theorem sharp_flow (hc : 0 ≤ c) : FlowTest K f (1-c) ↔ Universal K f c := by
  rw [sharp]
  exact ⟨fun h => by simpa using flow_converse h,fun h => flow_bound h hc⟩

end Recomb
#print axioms Recomb.flow_bound
#print axioms Recomb.flow_converse
#print axioms Recomb.sharp_flow
