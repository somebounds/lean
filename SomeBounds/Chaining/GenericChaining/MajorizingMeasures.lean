import SomeBounds.Chaining.GenericChaining.AdmissibleChain
import SomeBounds.Chaining.GenericChaining.GrowthCondition

/-!
# The majorizing measures bound for finite Euclidean sets

The local gain at level n contains the square root of the logarithm
of the capacity. Rescale width once to match the deterministic theorem.
-/

noncomputable section
open Finset
open Real (log log_pos sqrt_mul)
open scoped Classical
namespace GenericChaining

variable {d : ℕ} {T : Finset (V d)}

private def scale := 64 * √(2 * Real.pi) / √(log 2)

private theorem scale_pos : 0 < scale := by
  have := log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold scale
  positivity

private theorem rescale (n : ℕ) (σ : ℝ) :
    scale * (σ * (√(log (capacity n)) * (√(2 * Real.pi))⁻¹ / 2)) = 32 * weight n * σ := by
  rw [log_capacity, sqrt_mul (by positivity)]
  have : 0 < log 2 := log_pos (by norm_num)
  unfold scale weight
  field_simp
  ring

private theorem width_growth (d : ℕ) :
    Growth (fun A : Finset (V d) => scale * gaussWidth (A : Set (V d))) where
  nonneg A hA := mul_nonneg scale_pos.le (gaussWidth_nonneg hA.to_set A.finite_toSet.isBounded)
  mono := fun {A B} hA h => mul_le_mul_of_nonneg_left
    (gaussWidth_mono hA.to_set (coe_subset.mpr h) B.finite_toSet.isBounded) scale_pos.le
  gain := by
    intro n A t C σ b hσ hsep hne hsub hball hb
    have h := growthCondition A.finite_toSet.isBounded (two_le_capacity n) hσ t hsep
      C hne (fun i => coe_subset.mpr (hsub i)) hball (b := b / scale)
      (fun i => (div_le_iff₀ scale_pos).mpr (by rw [mul_comm]; exact hb i))
    have hg := mul_le_mul_of_nonneg_left h scale_pos.le
    rw [mul_add, mul_div_cancel₀ _ scale_pos.ne', rescale] at hg
    exact hg

/-- One constant for all dimensions and cardinalities. -/
def majorizingConstant := 72 * scale + 7 * √(2 * Real.pi)

theorem majorizingConstant_pos : 0 < majorizingConstant := by
  have := scale_pos
  unfold majorizingConstant
  positivity

/-- The tail bound uses the chain itself, before taking the infimum. -/
theorem majorizingChain (hne : T.Nonempty) :
    ∃ π, Admissible T π ∧ costLE T π (majorizingConstant * gaussWidth (T : Set (V d))) := by
  obtain ⟨π, hπ, hc⟩ := partition (width_growth d) hne
  refine ⟨π, hπ, fun x hx N => (hc x hx N).trans ?_⟩
  unfold majorizingConstant
  linarith [diam_le_width hne.to_set T.finite_toSet.isBounded]

/-- Talagrand's majorizing measures theorem, finite Euclidean form. -/
theorem majorizingMeasures (hne : T.Nonempty) :
    gamma2 T ≤ majorizingConstant * gaussWidth (T : Set (V d)) := by
  obtain ⟨π, hπ, hc⟩ := majorizingChain hne
  exact gamma2_le_of_chain (mul_nonneg majorizingConstant_pos.le
    (gaussWidth_nonneg hne.to_set T.finite_toSet.isBounded)) hπ hc

end GenericChaining
