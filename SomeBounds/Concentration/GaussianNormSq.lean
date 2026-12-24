import SomeBounds.Gaussian.GaussianGramConc
import SomeBounds.Concentration.GaussianMatrix
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Centered squared norm of a Gaussian vector at one fixed direction

Let `ν` be a centered Gaussian measure on `ℝ^m` whose covariance form satisfies
`D(v, v) ≤ C * ‖v‖ ^ 2`. Diagonalize its covariance operator in an orthonormal
eigenbasis `b` with eigenvalues `λ i ∈ [0, C]`. The coordinates `⟪b i, z⟫` are
jointly Gaussian with diagonal covariance, hence independent, and the `i`th has
law `N(0, λ i)`. Their joint law is therefore that of `(√(λ i) * g i)` for `g`
standard Gaussian, which is the law under which the public
`GaussianGramConc.weighted_chi2_tail` bounds `∑ i, λ i * (g i ^ 2 - 1)`. Parseval
gives `‖z‖ ^ 2 = ∑ i, ⟪b i, z⟫ ^ 2` and `E ‖z‖ ^ 2 = ∑ i, λ i`. No eigenvalue is
inverted, so singular covariances are included.

For a random `m × d` matrix with rows `B i` whose vector of all entries has a
centered Gaussian law `μ` with `‖covarianceBilin μ‖ ≤ C`, and a fixed `x` with
`‖x‖ ≤ 1`, the vector `Bx = (⟪B i, x⟫)_i` is a linear image of the entries. Its
covariance form at `v` is the entry covariance at the outer product `v ⊗ x`, so
it is at most `C * ‖v‖ ^ 2`. The rows may be dependent, `x` may be zero, and
`C` is in variance units throughout.

This is the fixed-unit-vector step in the proof of `eq:sparse1` of SDID
in the sparse-blocks argument. The source bounds the centered sum by
`8 (√(B₂ x₀) + b x₀)` with probability `2 e^{-x₀}`; here the public library
normalization `B₂ ≤ m C ^ 2`, `b ≤ C` is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace GenericChaining

/-- Independent centered normals with variances `λ i` are the coordinatewise
rescaling of a standard Gaussian vector by `√(λ i)`. -/
theorem pi_gaussianReal_eq_map_gaussPi {m : ℕ} (lam : Fin m → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    Measure.pi (fun i ↦ gaussianReal 0 (lam i).toNNReal) =
      (GaussianChevet.gaussPi m).map (fun x i ↦ Real.sqrt (lam i) * x i) := by
  have hfac : ∀ i, (gaussianReal 0 1).map (fun x ↦ Real.sqrt (lam i) * x) =
      gaussianReal 0 (lam i).toNNReal := by
    intro i
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt (hlam i), Real.coe_toNNReal _ (hlam i)]
  have : ∀ i, SigmaFinite ((gaussianReal 0 1).map (fun x ↦ Real.sqrt (lam i) * x)) :=
    fun i ↦ by rw [hfac i]; infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin m ↦ gaussianReal 0 1)
    (f := fun i (x : ℝ) ↦ Real.sqrt (lam i) * x)
    (fun i ↦ (measurable_const_mul _).aemeasurable)
  calc Measure.pi (fun i ↦ gaussianReal 0 (lam i).toNNReal)
      = Measure.pi (fun i ↦ (gaussianReal 0 1).map (fun x ↦ Real.sqrt (lam i) * x)) :=
        congrArg Measure.pi (funext fun i ↦ (hfac i).symm)
    _ = _ := h.symm

/-- The covariance form of a centered Gaussian measure on `ℝ^m` is diagonal in
some orthonormal basis: an eigenbasis of its covariance operator. -/
theorem exists_covarianceBilin_orthonormal {m : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsGaussian ν] (hmean : ∫ z, z ∂ν = 0) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)),
      ∀ i j, i ≠ j → covarianceBilin ν (b i) (b j) = 0 := by
  have h2 : MemLp id 2 ν := IsGaussian.memLp_two_id
  have hmean' : (∫ z, id z ∂ν) = 0 := hmean
  have hT : (covarianceOperator ν : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _).IsSymmetric :=
    (isPositive_covarianceOperator (μ := ν)).isSymmetric
  have hDT : ∀ x y, covarianceBilin ν x y =
      ⟪(covarianceOperator ν : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) x, y⟫ := fun x y ↦ by
    rw [covarianceBilin_apply h2, ContinuousLinearMap.coe_coe, covarianceOperator_inner h2,
      hmean']
    simp only [sub_zero]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  refine ⟨hT.eigenvectorBasis hdim, fun i j hij ↦ ?_⟩
  rw [hDT, hT.apply_eigenvectorBasis hdim i, inner_smul_left,
    (hT.eigenvectorBasis hdim).orthonormal.2 hij, mul_zero]

/-- In an orthonormal basis that diagonalizes the covariance, the coordinates of
a centered Gaussian vector are independent centered normals with variances
`λ i = covarianceBilin ν (b i) (b i)`. Their joint law is that of
`(√(λ i) * g i)` for a standard Gaussian vector `g`. -/
theorem map_coords_eq_map_gaussPi {m : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsGaussian ν] (hmean : ∫ z, z ∂ν = 0)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (hb : ∀ i j, i ≠ j → covarianceBilin ν (b i) (b j) = 0) :
    ν.map (fun z i ↦ ⟪b i, z⟫) = (GaussianChevet.gaussPi m).map
      (fun x i ↦ Real.sqrt (covarianceBilin ν (b i) (b i)) * x i) := by
  have h2 : MemLp id 2 ν := IsGaussian.memLp_two_id
  have hmeas_i : ∀ i, Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪b i, z⟫) :=
    fun i ↦ (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪b i, z⟫).measurable
  -- Jointly Gaussian and uncorrelated, hence independent.
  have hcov : ∀ i j, i ≠ j →
      cov[fun z ↦ ⟪b i, z⟫, fun z ↦ ⟪b j, z⟫; ν] = 0 := fun i j hij ↦ by
    rw [← covarianceBilin_apply_eq_cov h2, hb i j hij]
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ innerSL ℝ (b i)
  have hfun : (fun z ↦ fun i ↦ ⟪b i, z⟫) = fun z ↦ L (id z) := by
    funext z i
    simp [L]
  have hXG : HasGaussianLaw (fun z ↦ fun i ↦ ⟪b i, z⟫) ν := by
    rw [hfun]
    exact IsGaussian.hasGaussianLaw_id.map_fun L
  have hindep : iIndepFun (fun i (z : EuclideanSpace ℝ (Fin m)) ↦ ⟪b i, z⟫) ν :=
    hXG.iIndepFun_of_covariance_eq_zero hcov
  -- Each coordinate is `N(0, λ i)`.
  have hmarg : ∀ i, ν.map (fun z ↦ ⟪b i, z⟫) =
      gaussianReal 0 (covarianceBilin ν (b i) (b i)).toNNReal := fun i ↦ by
    let Li : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := innerSL ℝ (b i)
    have hLi : (⇑Li : EuclideanSpace ℝ (Fin m) → ℝ) = fun z ↦ ⟪b i, z⟫ := by
      funext z
      simp [Li]
    have hm0 : ν[Li] = 0 := by
      rw [Li.integral_comp_id_comm IsGaussian.integrable_id, hmean, map_zero]
    have hv : Var[Li; ν] = covarianceBilin ν (b i) (b i) := by
      rw [covarianceBilin_self h2, hLi]
    rw [← hLi, IsGaussian.map_eq_gaussianReal Li, hm0, hv]
  rw [hindep.map_fun_eq_pi_map (fun i ↦ (hmeas_i i).aemeasurable),
    ← pi_gaussianReal_eq_map_gaussPi _ fun i ↦ covarianceBilin_self_nonneg _]
  exact congrArg Measure.pi (funext hmarg)

/-- Parseval in any orthonormal basis gives `E ‖z‖ ^ 2 = ∑ i, λ i` for a centered
Gaussian measure. -/
theorem integral_norm_sq_eq_sum {m : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsGaussian ν] (hmean : ∫ z, z ∂ν = 0)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) :
    ∫ z, ‖z‖ ^ 2 ∂ν = ∑ i, covarianceBilin ν (b i) (b i) := by
  have h2 : MemLp id 2 ν := IsGaussian.memLp_two_id
  have hmean' : (∫ z, id z ∂ν) = 0 := hmean
  have hpars : ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ ^ 2 = ∑ i, ⟪b i, z⟫ ^ 2 := fun z ↦ by
    rw [← b.sum_sq_norm_inner_right z]
    simp only [Real.norm_eq_abs, sq_abs]
  have hsq : ∀ i, Integrable (fun z ↦ ⟪b i, z⟫ ^ 2) ν :=
    fun i ↦ (h2.const_inner (b i)).integrable_sq
  simp_rw [hpars]
  rw [integral_finsetSum _ (fun i _ ↦ hsq i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [covarianceBilin_apply h2, hmean']
  simp only [sub_zero, sq]

/-- **Centered squared norm of a Gaussian vector.** For a centered Gaussian
measure `ν` on `ℝ^m` with `covarianceBilin ν v v ≤ C * ‖v‖ ^ 2`, the squared norm
is integrable and has the two-sided sub-exponential tail of the public weighted
`χ²` bound. -/
theorem normSq_tail_of_isGaussian {m : ℕ} (hm : 0 < m)
    {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsGaussian ν] (hmean : ∫ z, z ∂ν = 0)
    {C : ℝ} (hC : 0 < C) (hD : ∀ v, covarianceBilin ν v v ≤ C * ‖v‖ ^ 2)
    {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun z ↦ ‖z‖ ^ 2) ν ∧
      ν.real {z | u ≤ |‖z‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂ν|} ≤
        2 * (Real.exp (-(u ^ 2 / (8 * (m : ℝ) * C ^ 2))) + Real.exp (-(u / (8 * C)))) := by
  have h2 : MemLp id 2 ν := IsGaussian.memLp_two_id
  refine ⟨(memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2, ?_⟩
  obtain ⟨b, hb⟩ := exists_covarianceBilin_orthonormal hmean
  -- Eigenvalues `λ i = D(b i, b i) ∈ [0, C]`.
  have hlam0 : ∀ i, 0 ≤ covarianceBilin ν (b i) (b i) := fun i ↦ covarianceBilin_self_nonneg _
  have hlamC : ∀ i, covarianceBilin ν (b i) (b i) ≤ C := fun i ↦ by
    have h := hD (b i)
    rwa [b.orthonormal.1 i, one_pow, mul_one] at h
  have hpars : ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ ^ 2 = ∑ i, ⟪b i, z⟫ ^ 2 := fun z ↦ by
    rw [← b.sum_sq_norm_inner_right z]
    simp only [Real.norm_eq_abs, sq_abs]
  have hA : MeasurableSet {y : Fin m → ℝ |
      u ≤ |∑ i, y i ^ 2 - ∑ i, covarianceBilin ν (b i) (b i)|} :=
    measurableSet_le measurable_const (by fun_prop : Continuous fun y : Fin m → ℝ ↦
      |∑ i, y i ^ 2 - ∑ i, covarianceBilin ν (b i) (b i)|).measurable
  have hY_meas : Measurable (fun (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) ↦ ⟪b i, z⟫) :=
    Measurable.of_eval fun i ↦
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪b i, z⟫).measurable
  have hS_meas : Measurable (fun (x : Fin m → ℝ) (i : Fin m) ↦
      Real.sqrt (covarianceBilin ν (b i) (b i)) * x i) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _
  have hset : {z | u ≤ |‖z‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂ν|} =
      (fun (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) ↦ ⟪b i, z⟫) ⁻¹' {y : Fin m → ℝ |
        u ≤ |∑ i, y i ^ 2 - ∑ i, covarianceBilin ν (b i) (b i)|} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, integral_norm_sq_eq_sum hmean b, hpars z]
  have hpre : (fun (x : Fin m → ℝ) (i : Fin m) ↦
      Real.sqrt (covarianceBilin ν (b i) (b i)) * x i) ⁻¹' {y : Fin m → ℝ |
        u ≤ |∑ i, y i ^ 2 - ∑ i, covarianceBilin ν (b i) (b i)|} =
      {x | u ≤ |∑ i, covarianceBilin ν (b i) (b i) * (x i ^ 2 - 1)|} := by
    ext x
    have hsum : ∑ i, (Real.sqrt (covarianceBilin ν (b i) (b i)) * x i) ^ 2 -
        ∑ i, covarianceBilin ν (b i) (b i) =
        ∑ i, covarianceBilin ν (b i) (b i) * (x i ^ 2 - 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam0 i)]; ring
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsum]
  rw [hset, ← map_measureReal_apply hY_meas hA, map_coords_eq_map_gaussPi hmean b hb,
    map_measureReal_apply hS_meas hA, hpre]
  exact GaussianGramConc.weighted_chi2_tail hm hC _ hlam0 hlamC hu

/-- The fixed-direction map `z ↦ Bx` from the vector of matrix entries. -/
def rowMap {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ ∑ j, z (i, j) * x j)
      map_add' := fun z w ↦ by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        ext i
        simp [Finset.mul_sum, mul_assoc] }

theorem rowMap_apply {m d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin m × Fin d)) (i : Fin m) :
    rowMap x z i = ∑ j, z (i, j) * x j := rfl

/-- On the entries of `B`, `rowMap x` gives `Bx`. -/
theorem rowMap_entries {m d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (B : Fin m → EuclideanSpace ℝ (Fin d)) :
    rowMap x (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ B ij.1 ij.2) :
      EuclideanSpace ℝ (Fin m × Fin d)) = WithLp.toLp 2 (fun i ↦ ⟪B i, x⟫) := by
  ext i
  rw [rowMap_apply, PiLp.toLp_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The adjoint of `rowMap x` sends `v` to the outer product `v ⊗ x`. -/
theorem adjoint_rowMap {m d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin m)) :
    (rowMap (m := m) x).adjoint v = outerVec v x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, rowMap_apply, RCLike.inner_apply, conj_trivial, outerVec,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Fixed direction, Gaussian matrix.** Let the vector of all entries of a
random `m × d` matrix with rows `B i` have a centered Gaussian law `μ` with
`‖covarianceBilin μ‖ ≤ C`. For fixed `x` with `‖x‖ ≤ 1`, `‖Bx‖ ^ 2` is
integrable and its centered version has the two-sided sub-exponential tail. -/
theorem normSq_tail_of_gaussian_matrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m d : ℕ} (hm : 0 < m) (B : Ω → Fin m → EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin m × Fin d))} [IsGaussian μ]
    (hG : HasLaw (fun ω ↦ (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ B ω ij.1 ij.2) :
      EuclideanSpace ℝ (Fin m × Fin d))) μ P)
    (hmean : ∫ z, z ∂μ = 0) {C : ℝ} (hC : 0 < C) (hcov : ‖covarianceBilin μ‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun ω ↦ ∑ i, ⟪B ω i, x⟫ ^ 2) P ∧
      P.real {ω | u ≤ |∑ i, ⟪B ω i, x⟫ ^ 2 - ∫ ω', ∑ i, ⟪B ω' i, x⟫ ^ 2 ∂P|} ≤
        2 * (Real.exp (-(u ^ 2 / (8 * (m : ℝ) * C ^ 2))) + Real.exp (-(u / (8 * C)))) := by
  set L : EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) := rowMap x
  -- `Bx` has law `μ.map L`.
  have hGY : HasLaw (fun ω ↦ (WithLp.toLp 2 (fun i ↦ ⟪B ω i, x⟫) : EuclideanSpace ℝ (Fin m)))
      (μ.map L) P := by
    have hfun : (fun ω ↦ (WithLp.toLp 2 (fun i ↦ ⟪B ω i, x⟫) : EuclideanSpace ℝ (Fin m))) =
        L ∘ (fun ω ↦ (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ B ω ij.1 ij.2) :
          EuclideanSpace ℝ (Fin m × Fin d))) :=
      funext fun ω ↦ (rowMap_entries x (B ω)).symm
    rw [hfun]
    exact (hasLaw_map L.continuous.aemeasurable).comp hG
  have hνmean : ∫ z, z ∂(μ.map L) = 0 := by
    rw [integral_map (f := fun z : EuclideanSpace ℝ (Fin m) ↦ z) L.continuous.aemeasurable
      aestronglyMeasurable_id, L.integral_comp_id_comm IsGaussian.integrable_id, hmean, map_zero]
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hD : ∀ v, covarianceBilin (μ.map L) v v ≤ C * ‖v‖ ^ 2 := fun v ↦ by
    rw [covarianceBilin_map IsGaussian.memLp_two_id L v v, adjoint_rowMap]
    have hnorm : ‖outerVec v x‖ * ‖outerVec v x‖ ≤ ‖v‖ ^ 2 := by
      rw [← sq, norm_outerVec_sq]
      simpa using mul_le_mul_of_nonneg_left hx2 (sq_nonneg ‖v‖)
    calc covarianceBilin μ (outerVec v x) (outerVec v x)
        ≤ ‖covarianceBilin μ‖ * ‖outerVec v x‖ * ‖outerVec v x‖ :=
          (Real.le_norm_self _).trans ((covarianceBilin μ).le_opNorm₂ _ _)
      _ = ‖covarianceBilin μ‖ * (‖outerVec v x‖ * ‖outerVec v x‖) := mul_assoc _ _ _
      _ ≤ C * ‖v‖ ^ 2 := mul_le_mul hcov hnorm (by positivity) hC.le
  obtain ⟨hint, htail⟩ := normSq_tail_of_isGaussian hm hνmean hC hD hu
  have hnormY : ∀ ω, ∑ i, ⟪B ω i, x⟫ ^ 2 =
      ‖(WithLp.toLp 2 (fun i ↦ ⟪B ω i, x⟫) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hE : ∫ ω, ∑ i, ⟪B ω i, x⟫ ^ 2 ∂P = ∫ z, ‖z‖ ^ 2 ∂(μ.map L) := by
    simp_rw [hnormY]
    exact hGY.integral_comp (f := fun z ↦ ‖z‖ ^ 2) (continuous_norm.pow 2).aestronglyMeasurable
  refine ⟨(hGY.integrable_comp hint).congr (ae_of_all _ fun ω ↦ (hnormY ω).symm), ?_⟩
  have hS : MeasurableSet {z : EuclideanSpace ℝ (Fin m) |
      u ≤ |‖z‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂(μ.map L)|} :=
    measurableSet_le measurable_const (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦
      |‖z‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂(μ.map L)|).measurable
  have hset : {ω | u ≤ |∑ i, ⟪B ω i, x⟫ ^ 2 - ∫ ω', ∑ i, ⟪B ω' i, x⟫ ^ 2 ∂P|} =
      (fun ω ↦ (WithLp.toLp 2 (fun i ↦ ⟪B ω i, x⟫) : EuclideanSpace ℝ (Fin m))) ⁻¹'
        {z | u ≤ |‖z‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂(μ.map L)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hE, hnormY ω]
  rw [hset, ← map_measureReal_apply_of_aemeasurable hGY.aemeasurable hS, hGY.map_eq]
  exact htail

end GenericChaining
