import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Semicontinuity.Basic

/-! Shapiro, Dentcheva and Ruszczyński (2009), Definition 7.35 and Theorems 7.36–7.37, give the Euclidean cases.
For Polish decision spaces, apply the measurable projection theorem (Kuksin and Shirikyan, 2012, Theorem 7.3.1)
to the strict sublevels of the jointly measurable integrand. Their projections are the strict sublevels of the infimum. -/

open MeasureTheory
open scoped ENNReal
namespace Shapiro

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The measurable-infimum rule on a Polish decision space, proved in `MeasurableProjection`. -/
def MeasurableInfimum : Prop :=
  ∀ [IsProbabilityMeasure μ] [μ.IsComplete] {D : Type} [TopologicalSpace D]
    [PolishSpace D] [MeasurableSpace D] [BorelSpace D] (f : Ω → D → EReal),
    Measurable (Function.uncurry f) → (∀ ω, LowerSemicontinuous (f ω)) →
    Measurable (fun ω ↦ ⨅ t, f ω t)

/-- On a discrete measurable space every value function is measurable. -/
theorem of_discrete [DiscreteMeasurableSpace Ω] : MeasurableInfimum μ := by
  intro _ _ D _ _ _ _ f _ _
  exact .of_discrete

variable {μ} [IsProbabilityMeasure μ] [μ.IsComplete]

theorem scalar (rule : MeasurableInfimum μ) (f : Ω → ℝ → EReal)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) := rule f hm hl

theorem pair (rule : MeasurableInfimum μ) (f : Ω → ℝ × ℝ → EReal)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) := rule f hm hl

theorem nonnegativePair (rule : MeasurableInfimum μ) (f : Ω → ℝ × ℝ → ℝ≥0∞)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) := by
  have he := pair (μ := μ) rule (fun ω t ↦ (f ω t : EReal)) (measurable_coe_ennreal_ereal.comp hm)
    (fun ω ↦ continuous_coe_ennreal_ereal.comp_lowerSemicontinuous (hl ω)
      (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))
  convert EReal.continuous_toENNReal.measurable.comp he using 1
  funext ω
  change (⨅ t, f ω t) = (⨅ t, (f ω t : EReal)).toENNReal
  apply le_antisymm
  · rw [← EReal.toENNReal_coe (x := ⨅ t, f ω t)]
    apply EReal.toENNReal_le_toENNReal
    exact le_iInf fun t ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le _ t)
  · exact le_iInf fun t ↦ (EReal.toENNReal_le_toENNReal (iInf_le _ t)).trans_eq EReal.toENNReal_coe

end Shapiro
