import SomeBounds.Discrepancy.MendelsonGaussian
import SomeBounds.Discrepancy.MendelsonSamples

/-!
# Hereditary discrepancy for a class with a countable pointwise core

Mendelson, Theorem A. The population assumption concerns a version of
the canonical Gaussian process (Definition 2.6). The pointwise core
concerns the representatives evaluated at the observations. These
requirements have different roles in the proof.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal

namespace SomeBounds.Discrepancy.Mendelson

/-- The population tails follow from the canonical Gaussian process.
We use them only on the countable core. Pointwise convergence on a
single full-measure set then transfers each signing to the whole class. -/
theorem pregaussian_pointwise_hereditary {A B E S Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure S} {Q : Measure E} {μ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
    [Nonempty B] [Countable B] {b : B → A}
    {f : A → E → ℝ} {L : ℝ} {hf : ∀ a, MemLp (f a) 2 Q}
    {X : ℕ → S → E} {Z : A → Ω → ℝ}
    (h : SubgaussianClass Q f hf L) (hg : Pregaussian μ (population Q f hf) Z)
    (core : PointwiseCore Q f b)
    (hind : iIndepFun X P) (hx : ∀ i, MeasurePreserving (X i) P Q) :
    ∀ ε > (0 : ℝ), Tendsto (fun k : ℕ => P.real
      {ω | ¬ ∀ I : Finset (Fin k), ∃ e : Fin k → Bool, ∀ a,
        |∑ i ∈ I, (if e i then (1 : ℝ) else -1) * f a (X i.val ω)| ≤ ε * √(k : ℝ)})
        atTop (𝓝 0) := by
  obtain ⟨hfin, ht⟩ := (hg.comp b).costs_gamma
  exact pointwise_hereditary h core hind hx hfin ht

end SomeBounds.Discrepancy.Mendelson
