import SomeBounds.Concentration.Psi2Conversions
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Psi-two bounds for centered Gaussian variables

A centered normal variable with variance at most `σ ^ 2` satisfies
`HasPsi2Bound` at scale `4 * σ`, including `σ = 0`. The Gaussian moment
generating function is a sub-Gaussian MGF certificate with the variance as
parameter. The shared conversion `DirksenMoments.psi_of_mgf` from
`SomeBounds.Concentration.Psi2Conversions` turns a certificate with parameter
at most `9 * L ^ 2` into the bound at `12 * L`; taking `L = σ / 3` gives `4 * σ`.

For a deterministic bilinear projection `∑ i, v i * ⟪ξ i, w⟫` of possibly
dependent rows, a centered normal law with variance at most
`(K * ‖v‖ * ‖w‖) ^ 2` gives the bound at `(4 * K) * ‖v‖ * ‖w‖`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal RealInnerProductSpace

namespace GenericChaining

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The Gaussian moment generating function is a sub-Gaussian MGF certificate
whose parameter is the variance. The MGF is a positive integral, so each
exponential is integrable. -/
theorem hasSubgaussianMGF_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) : HasSubgaussianMGF X v P where
  integrable_exp_mul t := by
    refine Integrable.of_integral_ne_zero ?_
    have h := mgf_gaussianReal hX t
    rw [mgf] at h
    rw [h]
    exact (exp_pos _).ne'
  mgf_le t := by
    rw [mgf_gaussianReal hX t]
    simp

/-- A centered normal variable with variance at most `σ ^ 2` has psi-two scale
`4 * σ`. At `σ = 0` the variable vanishes almost surely. -/
theorem hasPsi2Bound_of_hasLaw_gaussianReal {X : Ω → ℝ} {v : ℝ≥0} {σ : ℝ}
    (hX : HasLaw X (gaussianReal 0 v) P) (hσ : 0 ≤ σ) (hv : (v : ℝ) ≤ σ ^ 2) :
    HasPsi2Bound P X (4 * σ) := by
  have he : 4 * σ = 12 * (σ / 3) := by ring
  rw [he]
  exact DirksenMoments.psi_of_mgf (hasSubgaussianMGF_of_hasLaw_gaussianReal hX) (by positivity)
    (hv.trans_eq (by ring))

/-- A deterministic bilinear projection of possibly dependent rows `ξ i`,
centered normal with variance at most `(K * ‖v‖ * ‖w‖) ^ 2`, has psi-two scale
`(4 * K) * ‖v‖ * ‖w‖`. -/
theorem hasPsi2Bound_projection_of_gaussian {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ : Fin m → Ω → E) {K : ℝ} (hK : 0 ≤ K) (v : EuclideanSpace ℝ (Fin m)) (w : E) {s : ℝ≥0}
    (hlaw : HasLaw (fun ω ↦ ∑ i, v i * ⟪ξ i ω, w⟫) (gaussianReal 0 s) P)
    (hs : (s : ℝ) ≤ (K * ‖v‖ * ‖w‖) ^ 2) :
    HasPsi2Bound P (fun ω ↦ ∑ i, v i * ⟪ξ i ω, w⟫) ((4 * K) * ‖v‖ * ‖w‖) := by
  have h := hasPsi2Bound_of_hasLaw_gaussianReal hlaw (by positivity) hs
  simpa only [mul_assoc] using h

end GenericChaining
