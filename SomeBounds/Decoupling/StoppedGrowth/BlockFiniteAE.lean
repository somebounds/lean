import SomeBounds.Decoupling.StoppedGrowth.BlockAELaw
import SomeBounds.Decoupling.StoppedGrowth.BlockMean

/-!
# Almost surely finite stopping times

T can be any natural-valued version of the stop. The proof takes
place on a measurable set of full probability. This avoids completing
the observation filtration or altering any finite stopping event.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → E} {T : Ω → ℕ} {k : ℕ} {f : (Fin k → E) → ℝ}

open ProbabilityTheory
variable [IsProbabilityMeasure P]

set_option maxHeartbeats 700000 in
theorem finite_ae (hx : Source P μ X) {τ : Ω → WithTop ℕ}
    (ht : IsStoppingTime (StoppedU.past hx.obs) τ) (ha : ∀ᵐ ω ∂P, τ ω = ↑(T ω))
    (hk : 2 ≤ k) (hs : symmetricSlots f) (hf : Kernel μ p f) (hp : 1 ≤ p) (hu : p ≤ 2) :
    (∫⁻ ω, maximal p T X f ω ∂P) ≤ cost p k * terminal P μ p T X f ∧
    (terminal P μ p T X f ≠ ∞ →
      Integrable (fun ω => stat X f (T ω) ω) P ∧ (∫ ω, stat X f (T ω) ω ∂P) = 0) := by
  obtain ⟨S,hm,hS,he⟩ := full_set ha
  let Q := P.comap (Subtype.val : S → Ω)
  let Y := fun j (w : S) => X j w.val
  let R := fun w : S => T w.val
  have hv : MeasurePreserving (Subtype.val : S → Ω) Q P := full_law hm hS
  have : IsProbabilityMeasure (Q.map (Subtype.val : S → Ω)) := by
    rw [hv.map_eq]
    infer_instance
  have : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_of_map hv.measurable.aemeasurable
  have hy : Source Q μ Y := hx.pull hv
  have hr := hx.pull_stop (u := (Subtype.val : S → Ω)) (T := T) hy ht
    (fun w => he w.val w.property)
  have eq (v : Ω → ℝ≥0∞) : (∫⁻ w : S, v w.val ∂Q) = ∫⁻ ω, v ω ∂P := by
    exact (lintegral_subtype_comap (μ := P) hm v).trans (by
      rw [Measure.restrict_eq_self_of_ae_mem hS])
  have hz : terminal Q μ p R Y f = terminal P μ p T X f := by
    refine sum_congr rfl fun h _ => ?_
    exact eq (lastValue μ p T (partialAt X (stage f h)))
  constructor
  · rw [← eq (maximal p T X f),← hz]
    change (∫⁻ w, maximal p R Y f w ∂Q) ≤ cost p k * terminal Q μ p R Y f
    exact stopped_maximal (T := R) hy hr hk hs hf hp hu
  intro hfin
  rw [← hz] at hfin
  obtain ⟨hi,hmn⟩ := stopped_mean (T := R) hy hr hk hs hf hp hu hfin
  let U := fun ω => stat X f (T ω) ω
  have hi' : Integrable U (Q.map (Subtype.val : S → Ω)) :=
    (MeasurableEmbedding.subtype_coe hm).integrable_map_iff.mpr hi
  rw [hv.map_eq] at hi'
  refine ⟨hi',?_⟩
  have hi'' := integral_subtype_comap (μ := P) hm U
  rw [Measure.restrict_eq_self_of_ae_mem hS] at hi''
  exact hi''.symm.trans hmn

end SomeBounds.Decoupling.StoppedBlocks
end
