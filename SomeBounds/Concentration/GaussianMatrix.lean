import SomeBounds.Concentration.GaussianPsi2
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Bilinear projections of a Gaussian matrix

Let the vector of all entries of a random `m × d` matrix with rows `ξ i` have
a centered Gaussian law `μ` on `EuclideanSpace ℝ (Fin m × Fin d)`. The rows may
be dependent. For deterministic `v` and `w`, the bilinear form
`∑ i, v i * ⟪ξ i, w⟫` is the inner product of the entry vector with the outer
product `a = v ⊗ w`. The Gaussian law is defined by its maps under continuous
linear forms, so this projection is centered normal with variance
`covarianceBilin μ a a`. That variance is at most `‖covarianceBilin μ‖ * ‖a‖ ^ 2`,
and `‖a‖ = ‖v‖ * ‖w‖`. A covariance bound `K ^ 2` therefore gives the psi-two
scale `(4 * K) * ‖v‖ * ‖w‖`, including `K = 0`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal RealInnerProductSpace

namespace GenericChaining

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ}

/-- The outer product `v ⊗ w` as a vector of matrix entries. -/
def outerVec (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m × Fin d) :=
  WithLp.toLp 2 (fun ij ↦ v ij.1 * w ij.2)

/-- The bilinear form is the inner product with the outer product. -/
theorem inner_outerVec (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin d))
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ⟪outerVec v w,
      (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ x ij.1 ij.2) : EuclideanSpace ℝ (Fin m × Fin d))⟫ =
      ∑ i, v i * ⟪x i, w⟫ := by
  simp only [outerVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Euclidean norm of the outer product. -/
theorem norm_outerVec_sq (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    ‖outerVec v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, outerVec, Fintype.sum_prod_type,
    mul_pow, Finset.sum_mul_sum]

/-- Each bilinear projection of a centered Gaussian entry vector is centered
normal, with variance the covariance form at the outer product. -/
theorem hasLaw_bilinear_of_gaussian (ξ : Ω → Fin m → EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin m × Fin d))} [IsGaussian μ]
    (hG : HasLaw (fun ω ↦ (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ ξ ω ij.1 ij.2) :
      EuclideanSpace ℝ (Fin m × Fin d))) μ P)
    (hmean : ∫ z, z ∂μ = 0) (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ ∑ i, v i * ⟪ξ ω i, w⟫)
      (gaussianReal 0 (covarianceBilin μ (outerVec v w) (outerVec v w)).toNNReal) P := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin m × Fin d)) := innerSL ℝ (outerVec v w)
  have hLfun : (⇑L : EuclideanSpace ℝ (Fin m × Fin d) → ℝ) = fun u ↦ ⟪outerVec v w, u⟫ := by
    funext u
    simp [L]
  have hL : HasLaw L (gaussianReal (μ[L]) (Var[L; μ]).toNNReal) μ := by
    rw [← IsGaussian.map_eq_gaussianReal L]
    exact hasLaw_map L.continuous.aemeasurable
  have hm : μ[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, hmean, map_zero]
  have hv : Var[L; μ] = covarianceBilin μ (outerVec v w) (outerVec v w) := by
    rw [covarianceBilin_self IsGaussian.memLp_two_id, hLfun]
  rw [hm, hv] at hL
  have hf : (fun ω ↦ ∑ i, v i * ⟪ξ ω i, w⟫) = ⇑L ∘ (fun ω ↦
      (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ ξ ω ij.1 ij.2) :
        EuclideanSpace ℝ (Fin m × Fin d))) := by
    funext ω
    rw [Function.comp_apply, hLfun]
    exact (inner_outerVec v w (ξ ω)).symm
  rw [hf]
  exact hL.comp hG

/-- A covariance bound `K ^ 2` bounds the variance of every bilinear projection. -/
theorem covarianceBilin_outerVec_le {μ : Measure (EuclideanSpace ℝ (Fin m × Fin d))} {K : ℝ}
    (hC : ‖covarianceBilin μ‖ ≤ K ^ 2) (v : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin d)) :
    ((covarianceBilin μ (outerVec v w) (outerVec v w)).toNNReal : ℝ) ≤ (K * ‖v‖ * ‖w‖) ^ 2 := by
  rw [Real.coe_toNNReal']
  refine max_le ?_ (by positivity)
  calc covarianceBilin μ (outerVec v w) (outerVec v w)
      ≤ ‖covarianceBilin μ (outerVec v w) (outerVec v w)‖ := Real.le_norm_self _
    _ ≤ ‖covarianceBilin μ‖ * ‖outerVec v w‖ * ‖outerVec v w‖ :=
        (covarianceBilin μ).le_opNorm₂ _ _
    _ ≤ K ^ 2 * ‖outerVec v w‖ * ‖outerVec v w‖ := by gcongr
    _ = (K * ‖v‖ * ‖w‖) ^ 2 := by
        rw [mul_assoc, ← sq, norm_outerVec_sq]
        ring

/-- The projection input to the bilinear Chevet bound: a centered Gaussian law
for the vector of all entries, with covariance operator norm at most `K ^ 2`,
gives psi-two scale `(4 * K) * ‖v‖ * ‖w‖` for every deterministic `v` and `w`.
No independence and no measurability of the rows is assumed. -/
theorem hasPsi2Bound_bilinear_of_gaussian [IsProbabilityMeasure P]
    (ξ : Ω → Fin m → EuclideanSpace ℝ (Fin d)) {K : ℝ} (hK : 0 ≤ K)
    {μ : Measure (EuclideanSpace ℝ (Fin m × Fin d))} [IsGaussian μ]
    (hG : HasLaw (fun ω ↦ (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ ξ ω ij.1 ij.2) :
      EuclideanSpace ℝ (Fin m × Fin d))) μ P)
    (hmean : ∫ z, z ∂μ = 0) (hC : ‖covarianceBilin μ‖ ≤ K ^ 2)
    (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin d)) :
    HasPsi2Bound P (fun ω ↦ ∑ i, v i * ⟪ξ ω i, w⟫) ((4 * K) * ‖v‖ * ‖w‖) :=
  hasPsi2Bound_projection_of_gaussian (fun i ω ↦ ξ ω i) hK v w
    (hasLaw_bilinear_of_gaussian ξ hG hmean v w) (covarianceBilin_outerVec_le hC v w)

end GenericChaining
