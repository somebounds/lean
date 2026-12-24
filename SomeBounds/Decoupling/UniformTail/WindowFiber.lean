import SomeBounds.Decoupling.UniformTail.WindowBound
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Lower bounds for the sections of an event

Both the event and the set of conditioning points can be arbitrary.
Fubini applies to a measurable superset of the same outer measure.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.StrictWindow
open Rectangular

variable {m : ℕ} {S E H : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    {D : Fin m → Type*} [∀ j, Fintype (D j)] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → E) (t : ℝ)

lemma fiber_prod {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ρ : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (F : Set (U × V)) (B : Set V) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ v ∈ B, c ≤ μ.real {u | (u,v) ∈ F}) :
    c * ρ.real B ≤ (μ.prod ρ).real F := by
  let G := toMeasurable (μ.prod ρ) F
  have hg : MeasurableSet G := measurableSet_toMeasurable _ _
  let f (v : V) := μ ((fun u => (u,v)) ⁻¹' G)
  have hf : Measurable f := measurable_measure_prodMk_right hg
  have hi : B ⊆ {v | ENNReal.ofReal c ≤ f v} := by
    intro v hv
    exact ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr (hb v hv)).trans
      (measure_mono fun u hu => subset_toMeasurable (μ.prod ρ) F hu)
  have he : ENNReal.ofReal c * ρ B ≤ (μ.prod ρ) F := by
    rw [← show (μ.prod ρ) G = (μ.prod ρ) F from measure_toMeasurable F,Measure.prod_apply_symm hg]
    exact (mul_le_mul_right (measure_mono hi) _).trans (mul_meas_ge_le_lintegral hf _)
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at ht
  exact ht

lemma from_bad_section {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ρ : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (F : Set (U × V)) (B : Set V) {β : ℝ} (hβ : β ≤ 1)
    (hb : ∀ v ∈ B, μ.real {u | (u,v) ∉ F} ≤ β) :
    (1 - β) * ρ.real B ≤ (μ.prod ρ).real F := by
  refine fiber_prod μ ρ F B (sub_nonneg.mpr hβ) fun v hv => ?_
  have he : {u | (u,v) ∉ F} ∪ {u | (u,v) ∈ F} = Set.univ := by ext; simp; tauto
  have hu := measureReal_union_le (μ := μ) {u | (u,v) ∉ F} {u | (u,v) ∈ F}
  rw [he,probReal_univ] at hu
  linarith [hb v hv]

lemma uniform_limit {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (A : ℝ → Set U) (ha : Monotone A) (t : ℝ) (B : Set U) {β : ℝ}
    (hB : ∀ x ∈ B, ∃ u < t, x ∈ A u)
    (hu : ∀ u < t, μ.real (A u) ≤ β) :
    μ.real B ≤ β := by
  let F := fun u : Set.Iio t => A u
  have hf : Monotone F := fun _ _ h => ha h
  have hi : B ⊆ ⋃ u : Set.Iio t, F u := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := hB x hx
    exact Set.mem_iUnion.mpr ⟨⟨u,hu⟩,hx⟩
  refine (measureReal_mono hi).trans ?_
  have hp := (measureReal_nonneg.trans (hu (t-1) (by linarith)))
  change (μ _).toReal ≤ _
  apply (ENNReal.toReal_le_of_le_ofReal hp)
  rw [hf.measure_iUnion]
  exact iSup_le fun u => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp).mpr
    (hu u u.property)

end SomeBounds.Decoupling.StrictWindow
end
