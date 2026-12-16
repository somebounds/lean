import SomeBounds.Inference.InferenceCoverage

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace InferenceToolkit

/-- Pólya's theorem with a rescaled Gaussian limit, in the strict-error form used for coverage. -/
theorem polya_scaled_normal (σ : ℝ) (hσ : 0 < σ) (F : ℕ → ℝ → ℝ)
    (hm : ∀ n, Monotone (F n)) (hb : ∀ n t, F n t ∈ Set.Icc 0 1)
    (hp : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (cdf (gaussianReal 0 1) (t/σ)))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t, |F n t - cdf (gaussianReal 0 1) (t/σ)| < ε := by
  let ν := gaussianReal 0 1
  have hc := (continuous_cdf ν).comp (continuous_id.div_const σ)
  have hmon : Monotone (fun t : ℝ ↦ cdf ν (t/σ)) :=
    (cdf ν).mono.comp (fun _ _ h ↦ div_le_div_of_nonneg_right h hσ.le)
  intro ε hε
  have h := polya hc hmon ((tendsto_cdf_atBot ν).comp (tendsto_id.atBot_div_const hσ))
    ((tendsto_cdf_atTop ν).comp (tendsto_id.atTop_div_const hσ)) hm
    (fun n t ↦ (hb n t).1) (fun n t ↦ (hb n t).2) hp (ε/2) (half_pos hε)
  exact h.mono fun _ hn t ↦ (hn t).trans_lt (half_lt_self hε)

end InferenceToolkit
