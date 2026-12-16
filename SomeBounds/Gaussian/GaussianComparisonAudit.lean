import SomeBounds.Gaussian.GaussianComparison

/-! Axiom audit and the Idio consumer check.

The definition below is copied verbatim from
`idiosyncratic-randomization-canonical/checks/Proofs/PanelRampGaussian.lean` (lines 4–6),
and the `example` type is the `sudakovFernique` field of `PermutationLiterature`
(`checks/Permutation.lean`) and the `S7BernsteinLiterature` hypothesis, copied verbatim. -/

open MeasureTheory ProbabilityTheory

namespace PanelSampling
noncomputable def gaussianMax {n k : ℕ} (B : Fin k → Fin n → ℝ) : ℝ :=
  ∫ g, ⨆ j, ∑ i, g i * B j i ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)

example : ∀ n k [NeZero k] (B C : Fin k → Fin n → ℝ),
    (∀ j l, (∑ i,(B j i-B l i)^2) ≤ ∑ i,(C j i-C l i)^2) → gaussianMax B ≤ gaussianMax C :=
  fun _ _ _ B C h => GaussianComparison.sudakovFernique_pi B C h

example {n : ℕ} : ∀ k [NeZero k] (B C : Fin k → Fin n → ℝ),
    (∀ j l, (∑ i, (B j i-B l i)^2) ≤ ∑ i, (C j i-C l i)^2) → gaussianMax B ≤ gaussianMax C :=
  fun _ _ B C h => GaussianComparison.sudakovFernique_pi B C h
end PanelSampling

#print axioms FoML.ToMathlib.integral_mul_gaussianReal_eq_integral_deriv
#print axioms FoML.ToMathlib.integral_mul_stdGaussianPi_eq_integral_partial
#print axioms FoML.ToMathlib.integral_mulVec_mul_eq_sum_integral
#print axioms FoML.ToMathlib.integral_iSup_mulVec_le
#print axioms FoML.ToMathlib.integral_iSup_linear_le
#print axioms GaussianComparison.sudakovFernique_pi
