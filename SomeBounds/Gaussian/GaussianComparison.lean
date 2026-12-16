import SomeBounds.Vendor.FoML.ToMathlib.SudakovFernique

/-!
# Gaussian comparison: consumer-facing statements

Restates the ported FoML Sudakov–Fernique theorem
(`FoML.ToMathlib.integral_iSup_linear_le`) with the product Gaussian written out and the
summand in the order `g i * B j i`, which is the form of `PanelSampling.gaussianMax` in
`idiosyncratic-randomization-canonical/checks/Proofs/PanelRampGaussian.lean`.
Gaussian integration by parts is `FoML.ToMathlib.integral_mul_stdGaussianPi_eq_integral_partial`
(coordinate form) and `FoML.ToMathlib.integral_mulVec_mul_eq_sum_integral` (covariance form).
-/

open MeasureTheory ProbabilityTheory

namespace GaussianComparison

open FoML.ToMathlib

/-- **Sudakov–Fernique, finite form.** If the increments of `B g` are dominated by those of
`C g`, the expected maximum of `B g` is at most that of `C g`, for `g` standard Gaussian. -/
theorem sudakovFernique_pi {n k : ℕ} [NeZero k] (B C : Fin k → Fin n → ℝ)
    (h : ∀ j l, (∑ i, (B j i - B l i) ^ 2) ≤ ∑ i, (C j i - C l i) ^ 2) :
    (∫ g, ⨆ j, ∑ i, g i * B j i ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤
      ∫ g, ⨆ j, ∑ i, g i * C j i ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  have key := integral_iSup_linear_le (M := k) C B h
  have e (D : Fin k → Fin n → ℝ) :
      (fun g : Fin n → ℝ => ⨆ j, ∑ i, g i * D j i) = fun g => ⨆ j, ∑ i, D j i * g i :=
    funext fun g => by simp_rw [mul_comm (g _)]
  rw [e B, e C]
  exact key

end GaussianComparison
