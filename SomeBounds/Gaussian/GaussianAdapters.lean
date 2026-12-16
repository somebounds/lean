import SomeBounds.Vendor.SLT.GaussianLipConcen
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory GaussianMeasure
namespace GaussianAdapters

theorem euclideanLaw (n : ℕ) :
    stdGaussianE n = stdGaussian (EuclideanSpace ℝ (Fin n)) := map_pi_eq_stdGaussian

/-- The lower tail for a nonnegative threshold, including the zero-dimensional Gaussian law. -/
theorem lowerTail (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (K : NNReal) (t : ℝ)
    (hf : LipschitzWith K f) (hK : 0 < K) (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {z | f z ≤ ∫ x, f x ∂(stdGaussian _) - t}
      ≤ Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  cases n with
  | zero =>
    have hconst : f = fun _ ↦ f 0 := funext fun z ↦ congrArg f (Subsingleton.elim z 0)
    rw [hconst, integral_const]
    simp [not_le.mpr ht, Measure.real_def, Real.exp_nonneg]
  | succ n =>
    have hneg : LipschitzWith K (fun x ↦ -f x) := hf.neg
    have h := GaussianLipConcen.gaussian_lipschitz_concentration_one_sided
      (Nat.succ_pos n) hK hneg t ht
    dsimp only at h
    rw [integral_neg, euclideanLaw] at h
    refine (measureReal_mono ?_).trans h
    intro z hz
    change f z ≤ _ - t at hz
    change t ≤ -f z - -_
    linarith

end GaussianAdapters
