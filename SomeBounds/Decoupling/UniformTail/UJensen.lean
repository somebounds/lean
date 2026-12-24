import SomeBounds.Decoupling.UniformTail.UMix

/-!
# Jensen's inequality for the binomial average
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {j k b m N : ℕ}

lemma mix_square (N : ℕ) (f : ℕ → ℝ) :
    (mix N f)^2 ≤ mix N (fun i => f i^2) := by
  have ht : ∀ i ≤ N, f i * (2*mix N f) ≤ f i^2 + (mix N f)^2 := by
    intro i _
    linarith only [sq_nonneg (f i - mix N f)]
  have h := mix_le ht
  rw [mix_mul,mix_add,mix_const] at h
  linarith only [h]

lemma mix_fourth (N : ℕ) (f : ℕ → ℝ) :
    (mix N f)^4 ≤ mix N (fun i => f i^4) := by
  have h := (pow_le_pow_left₀ (sq_nonneg _) (mix_square N f) 2).trans
    (mix_square N (fun i => f i^2))
  simpa only [← pow_mul,show 2*2 = 4 from rfl] using h

end SomeBounds.Decoupling.UniformTail
end
