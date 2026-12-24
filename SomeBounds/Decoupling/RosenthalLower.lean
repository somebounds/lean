import SomeBounds.Decoupling.PredictedReverse
import SomeBounds.Decoupling.Rosenthal

/-! The other side of Rosenthal's inequality. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset MartingaleConcentration
open scoped ENNReal

namespace SomeBounds.Decoupling.Burkholder
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ} {p : ℝ} {n : ℕ}

lemma variation_lower (hp : 2 ≤ p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, predictableVariation μ ℱ M n ω ^ (p/2) ∂μ) + jumpMoment μ M n p ≤
      ((p/2)^(p/2) + 1) * (∫ ω, variation M n ω ^ (p/2) ∂μ) := by
  have hq : 1 ≤ p/2 := by linarith
  have hx : ∀ i ω, 0 ≤ jumpSq M i ω := fun _ _ ↦ sq_nonneg _
  have hl := square_lp hp hM hL
  have a := predicted_reverse hq hx (square_meas hM) hl
  have b := individual_power hq hx hl
  rw [predicted_moment] at a
  rw [add_mul,one_mul]
  simpa only [jumpMoment,total,jumpSq,variation,sq_power] using add_le_add a b

theorem rosenthal_lower (hp : 2 ≤ p) (hM : Martingale M ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, predictableVariation μ ℱ M n ω ^ (p/2) ∂μ) + jumpMoment μ M n p ≤
      ((p/2)^(p/2) + 1) * ratio p ^ p * (∫ ω, ‖M n ω‖ ^ p ∂μ) := by
  have ht : 1 < p := by linarith
  have hY := orthogonal_martingale hM
  have hz : orthogonalPath M 0 =ᵐ[μ] 0 := by simp [orthogonalPath,partialSums]
  have a := moment ht hM hY hm hz (fun i _ ↦ ae_of_all _ fun ω ↦ (equal_steps M i ω).le) hL
  rw [orthogonal_moment] at a
  have pp := zero_lt_one.trans ht
  rw [mul_assoc]
  exact (variation_lower hp hM hL).trans
    (mul_le_mul_of_nonneg_left a (by positivity))

end SomeBounds.Decoupling.Burkholder
end
