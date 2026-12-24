import SomeBounds.Decoupling.UniformTail.UTransfer
import SomeBounds.Decoupling.UniformTail.UCube
import SomeBounds.Decoupling.UniformTail.UMixture
import SomeBounds.Decoupling.UniformTail.UShort

/-!
# Uniform fourth moments on a level of the subset lattice
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

theorem mixed_fourth (w : (Fin m ↪ I) → ℝ) :
    mix (Fintype.card I) (fun i => moment i 4 (fun A => ordinary A w)) ≤
      (3^(7*m)*mix (Fintype.card I) (fun i => moment i 2 (fun A => ordinary A w)))^2 := by
  have he := cube w
  rw [mixture (fun A : Finset I => (ordinary A w)^4),
    mixture (fun A : Finset I => (ordinary A w)^2)] at he
  exact he

theorem slice_fourth (w : (Fin m ↪ I) → ℝ) (hm : 1 ≤ m) (hk : m ≤ k)
    (hn : 2*k ≤ Fintype.card I) (hx : Fintype.card I ≤ 32*k) :
    moment k 4 (fun A => ordinary A w) ≤ B m * (moment k 2 (fun A => ordinary A w))^2 := by
  by_cases h : k < 2*m
  · exact tiny _ (by omega) h hx
  have hf := ordinary_consistent w
  have ho := mix_lower hf hm (le_of_not_gt h) (by omega) hx
  have hp := mix_upper hf hm hk hn
  have hh := (ho.trans (mixed_fourth w)).trans
    (pow_le_pow_left₀ (mul_nonneg (by positivity)
      (mix_nn fun _ _ => moment_nn (by decide) _ _))
      (mul_le_mul_of_nonneg_left hp (by positivity)) 2)
  have hy := cancel_count hm (Cpos (show m ≤ Fintype.card I by omega)) hh
  rw [to_scale hf,to_scale hf]
  refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
  ring

end SomeBounds.Decoupling.UniformTail
end
