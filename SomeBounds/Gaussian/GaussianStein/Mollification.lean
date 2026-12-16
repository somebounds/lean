import SomeBounds.Vendor.FoML.ToMathlib.GaussianPi
import SomeBounds.Vendor.SLT.GaussianSobolevDense.Defs

/-!
# Mollifying a Lipschitz map

For each fixed evaluation point, translation and reflection preserve volume.
Rademacher's theorem gives differentiability of the integrand almost
everywhere, and the Lipschitz bound permits differentiation under the
integral. Normalized smooth bumps then recover both the map and its
derivative at their Lebesgue points.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Convolution ContDiff

noncomputable section

namespace GaussianStein

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Transport the product law used in the coordinate integration formula to Euclidean space. -/
theorem map_stdGaussianPi (n : ℕ) :
    (FoML.ToMathlib.stdGaussianPi n).map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
      stdGaussian (Space n) := map_pi_eq_stdGaussian

private theorem pi_ac {α : Type*} [MeasurableSpace α] :
    ∀ (n : ℕ) {μ ν : Fin n → Measure α} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
      (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, μ, ν, _, _, h => by
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq]
    exact ((h 0).prod (pi_ac n fun _ ↦ h _)).map (MeasurableEquiv.measurable _)

/-- The standard Gaussian law gives zero mass to Lebesgue null sets in every dimension. -/
theorem stdGaussian_ac_volume (n : ℕ) : stdGaussian (Space n) ≪ volume := by
  rw [← map_stdGaussianPi n, ← (PiLp.volume_preserving_toLp (ι := Fin n)).map_eq]
  exact (pi_ac n fun _ ↦ gaussianReal_absolutelyContinuous 0 one_ne_zero).map
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {f : Space n → F}

/-- Differentiate a convolution against a continuous compactly supported kernel. -/
theorem fderiv_convolution_of_lipschitz {K : ℝ≥0} (hf : LipschitzWith K f)
    {ρ : Space n → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (x : Space n) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ f) x := by
  have hi := (hρc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hρ hf.continuous.locallyIntegrable (μ := volume) x).integrable
  have hd : ∀ᵐ y ∂volume, DifferentiableAt ℝ f (x - y) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hf.ae_differentiableAt
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun z y ↦ ρ y • f (z - y)) (F' := fun y ↦ ρ y • fderiv ℝ f (x - y))
    (bound := fun y ↦ ‖ρ y‖ * K) (x₀ := x) (μ := volume) (s := Set.univ)
    univ_mem (fun z _ ↦ (hρ.smul (hf.continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable) hi ?_ ?_
    ((hρ.integrable_of_hasCompactSupport hρc).norm.mul_const _) ?_).2.fderiv
  · exact (hρ.measurable.smul ((measurable_fderiv ℝ f).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with y z _
    rw [← smul_sub, norm_smul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [sub_sub_sub_cancel_right] using hf.norm_sub_le (z - y) (x - y)
  · filter_upwards [hd] with y hy
    exact (hy.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).const_smul (ρ y)

/-- The scalar product mollifier commutes with the Fréchet derivative of a Lipschitz map. -/
theorem fderiv_mollify_of_lipschitz {g : Space n → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε) (x : Space n) :
    fderiv ℝ (GaussianSobolev.mollify ε g) x =
      ∫ y, GaussianSobolev.stdMollifierPi n ε y • fderiv ℝ g (x - y) := by
  have he : GaussianSobolev.mollify ε g =
      (GaussianSobolev.stdMollifierPi n ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
    funext z
    simp only [GaussianSobolev.mollify, convolution, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, mul_comm]
  rw [he]
  exact fderiv_convolution_of_lipschitz hg (GaussianSobolev.stdMollifierPi_contDiff hε).continuous
    (GaussianSobolev.stdMollifierPi_hasCompactSupport hε) x

/-- Dominated convergence in Gaussian L², with a common real-valued envelope. -/
theorem tendsto_L2_of_dominated {G : Type*} [NormedAddCommGroup G]
    {g : ℕ → Space n → G} {u : Space n → G} {b : Space n → ℝ}
    (hu : MemLp u 2 (stdGaussian _)) (hb : MemLp b 2 (stdGaussian _))
    (hg : ∀ k, AEStronglyMeasurable (g k) (stdGaussian _))
    (hbound : ∀ k, ∀ᵐ x ∂stdGaussian (Space n), ‖g k x‖ ≤ b x)
    (ht : ∀ᵐ x ∂stdGaussian (Space n), Tendsto (fun k ↦ g k x) atTop (𝓝 (u x))) :
    Tendsto (fun k ↦ eLpNorm (g k - u) 2 (stdGaussian _)) atTop (𝓝 0) := by
  refine tendsto_Lp_of_tendsto_ae (by norm_num) (by simp) hg hu ?_ ?_ ht
  · refine unifIntegrable_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.mp
      (unifIntegrable_const (ι := ℕ) (by norm_num) (by simp) hb) ε hε
    refine ⟨δ, hδ, fun k s hs ↦ le_trans ?_ (h k s hs)⟩
    exact eLpNorm_mono_ae_real (hg k).restrict ((hbound k).filter_mono ae_restrict_le)
  · intro ε _
    exact ⟨Set.univ, measure_ne_top _ _, fun _ ↦ by simp⟩

private def bump (n k : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩

private theorem tendsto_bump_L2 {u : Space n → F} (hu : LocallyIntegrable u volume)
    {C : ℝ} (hb : ∀ x, ‖u x‖ ≤ C) :
    Tendsto (fun k ↦ eLpNorm (((bump n k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] u) - u) 2 (stdGaussian _)) atTop (𝓝 0) := by
  have hm : MemLp u 2 (stdGaussian _) := MemLp.of_bound
    (hu.aestronglyMeasurable.mono_ac (stdGaussian_ac_volume n)) C (.of_forall hb)
  refine tendsto_L2_of_dominated hm (memLp_const C) (fun k ↦
    ((bump n k).hasCompactSupport_normed.continuous_convolution_left _
      (bump n k).continuous_normed hu).aestronglyMeasurable) ?_ ?_
  · intro k
    filter_upwards with x
    let φ := bump n k
    refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const C) ?_).trans_eq ?_
    · filter_upwards with y
      rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hb _) (φ.nonneg_normed _)
    · rw [integral_mul_const, φ.integral_normed, one_mul]
  · apply Filter.Eventually.filter_mono (stdGaussian_ac_volume n).ae_le
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := bump n) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat
      (.of_forall fun k ↦ by simp only [bump]; linarith) hu

/-- Smooth compactly supported approximation of a globally Lipschitz map of compact support. -/
theorem exists_smooth_of_lipschitz {K : ℝ≥0} (hf : LipschitzWith K f) (hc : HasCompactSupport f) :
    ∃ g : ℕ → Space n → F, (∀ k, ContDiff ℝ ∞ (g k)) ∧ (∀ k, HasCompactSupport (g k)) ∧
      Tendsto (fun k ↦ eLpNorm (g k - f) 2 (stdGaussian _)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fderiv ℝ (g k) - fderiv ℝ f) 2 (stdGaussian _)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  have hd : ∀ x, ‖fderiv ℝ f x‖ ≤ K := fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hf
  have hi : LocallyIntegrable (fderiv ℝ f) volume :=
    (continuous_const (y := (K : ℝ))).locallyIntegrable.mono
      (measurable_fderiv ℝ f).aestronglyMeasurable
      (.of_forall fun x ↦ (hd x).trans (Real.le_norm_self _))
  refine ⟨fun k ↦ (bump n k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f,
    fun k ↦ (bump n k).hasCompactSupport_normed.contDiff_convolution_left _
      (bump n k).contDiff_normed hf.continuous.locallyIntegrable,
    fun k ↦ (bump n k).hasCompactSupport_normed.convolution _ hc,
    tendsto_bump_L2 hf.continuous.locallyIntegrable hC, ?_⟩
  have he (k : ℕ) : fderiv ℝ ((bump n k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) =
      (bump n k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ f :=
    funext (fderiv_convolution_of_lipschitz hf (bump n k).continuous_normed
      (bump n k).hasCompactSupport_normed)
  simp_rw [he]
  exact tendsto_bump_L2 hi hd

end GaussianStein
