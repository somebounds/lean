import SomeBounds.Gaussian.GaussianStein.SteinFactors

/-! # The Wasserstein-1 normal approximation bound -/

open MeasureTheory ProbabilityTheory
open scoped Convolution

namespace GaussianStein

/-- Smoothing at scale `ε` preserves the Lipschitz constant. -/
private theorem smooth_test {h : ℝ → ℝ} (hl : LipschitzWith 1 h) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith 1 g ∧ ∀ x, |g x - h x| ≤ ε := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos he, half_lt_self he⟩
  let M := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let g := ρ.normed volume ⋆[M, volume] h
  have hc : ContDiff ℝ 1 g := ρ.hasCompactSupport_normed.contDiff_convolution_left M
    ρ.contDiff_normed hl.continuous.locallyIntegrable
  refine ⟨g, hc, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · have hi (t : ℝ) := ((ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left M
      ρ.continuous_normed hl.continuous.locallyIntegrable (μ := volume) t).integrable
    rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm]
    unfold g convolution
    rw [← integral_sub (hi x) (hi y)]
    refine (norm_integral_le_of_norm_le (ρ.integrable_normed.mul_const ‖x - y‖) ?_).trans_eq ?_
    · filter_upwards with z
      simp only [M, ContinuousLinearMap.lsmul_apply, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (ρ.nonneg_normed z)]
      apply mul_le_mul_of_nonneg_left _ (ρ.nonneg_normed _)
      simpa only [sub_sub_sub_cancel_right, NNReal.coe_one, one_mul] using
        hl.norm_sub_le (x - z) (y - z)
    · rw [integral_mul_const, ρ.integral_normed, one_mul]
  · rw [← Real.dist_eq]
    apply ρ.dist_normed_convolution_le hl.continuous.aestronglyMeasurable
    intro y hy
    simpa only [NNReal.coe_one, one_mul] using
      (hl.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left
        (show dist y x ≤ ε from le_of_lt hy) (by positivity))

private theorem smooth_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h g : Ω → ℝ} {ε : ℝ} (hi : Integrable h P)
    (hg : AEStronglyMeasurable g P) (he : ∀ x, |g x - h x| ≤ ε) :
    Integrable g P ∧ |(∫ x, g x ∂P) - ∫ x, h x ∂P| ≤ ε := by
  have hb : ∀ᵐ x ∂P, ‖g x - h x‖ ≤ ε :=
    ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using he x
  have hd : Integrable (g - h) P :=
    (integrable_const ε).mono' (hg.sub hi.aestronglyMeasurable) hb
  have hgi : Integrable g P := by simpa using hd.add hi
  refine ⟨hgi, ?_⟩
  rw [← integral_sub hgi hi, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const ε) hb).trans_eq (by simp)

/-- Ross's Wasserstein-1 bound for normal approximation. The Stein discrepancy
on smooth test functions controls every 1-Lipschitz expectation difference. -/
theorem steinW1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ) (B : ℝ) (hW : Integrable W P)
    (hB : ∀ f : ℝ → ℝ, SteinTestClass f →
      |∫ ω, (deriv f (W ω) - W ω * f (W ω)) ∂P| ≤ B)
    (h : ℝ → ℝ) (hl : LipschitzWith 1 h)
    (hw : Integrable (fun ω ↦ h (W ω)) P) (hz : Integrable h (gaussianReal 0 1)) :
    |∫ ω, h (W ω) ∂P - ∫ z, h z ∂(gaussianReal 0 1)| ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨g, hc, hg, hu⟩ := smooth_test hl (half_pos he)
  obtain ⟨gi, gz⟩ := smooth_expectation hz hc.continuous.aestronglyMeasurable hu
  obtain ⟨gw, gwh⟩ := smooth_expectation (g := fun ω ↦ g (W ω)) hw
    (hc.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable) (fun ω ↦ hu (W ω))
  have hb := hB _ (Normal.solution_mem hc hg gi)
  simp_rw [fun x ↦ (Normal.solution_deriv hc.continuous gi x).deriv, add_sub_cancel_right] at hb
  rw [integral_sub gw (integrable_const _), integral_const, probReal_univ, one_smul] at hb
  exact abs_le.mpr ⟨by linarith [(abs_le.mp gz).1, (abs_le.mp gwh).2, (abs_le.mp hb).1],
    by linarith [(abs_le.mp gz).2, (abs_le.mp gwh).1, (abs_le.mp hb).2]⟩

end GaussianStein
