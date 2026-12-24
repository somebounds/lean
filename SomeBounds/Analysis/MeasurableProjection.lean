/- Dhruv Gupta (2026), Formal Learning Theory Kernel: Lean4 Formalization of the Fundamental Theorem of Statistical Learning.
The Lean 4.36 port is in FLTCompat at 69efbb0dfcbe5d72d8bf905ab58efc417a08abeb, FLTCompat/AnalyticMeasurability.lean.
https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel/blob/cdc4fc3df3d4f9487c7f91872487a8eff120d188/FLT_Proofs/PureMath/ChoquetCapacity.lean
https://github.com/Zetetic-Dhruv/formal-learning-theory-kernel/blob/cdc4fc3df3d4f9487c7f91872487a8eff120d188/FLT_Proofs/PureMath/AnalyticMeasurability.lean
See licenses/FLTCompat-LICENSE and PROVENANCE.md. -/
import SomeBounds.Analysis.Shapiro
import FLTCompat.AnalyticMeasurability

open MeasureTheory Set Filter Topology

/-! ## Measurable projections and infima

Encode the countably many events used to construct a product-measurable set in
Baire space. Project there and pull the resulting null-measurable set back to Ω. -/

namespace MeasurableProjection
variable {Ω : Type*} [MeasurableSpace Ω]
private abbrev Code := ℕ → ℕ

private theorem codeSet {D : Type} [MeasurableSpace D] {s : Set (Ω × D)} (hs : MeasurableSet s) :
    ∃ u : Ω → Code, Measurable u ∧ ∃ B : Set (Code × D), MeasurableSet B ∧
      ∀ ω t, (ω,t) ∈ s ↔ (u ω,t) ∈ B := by
  classical
  rw [← generateFrom_prod] at hs
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC s h _ =>
    rcases h with ⟨a,ha,b,hb,rfl⟩
    change MeasurableSet a at ha
    change MeasurableSet b at hb
    refine ⟨fun ω _ => if ω ∈ a then 1 else 0, ?_, {x : Code | x 0 = 1} ×ˢ b, ?_, ?_⟩
    · exact Measurable.of_eval fun _ => Measurable.ite ha measurable_const measurable_const
    · exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).prod hb
    · intro ω t
      by_cases hω : ω ∈ a <;> simp [hω]
  | empty => exact ⟨fun _ _ => 0, measurable_const, ∅, MeasurableSet.empty, fun _ _ => Iff.rfl⟩
  | compl s _ ih =>
    obtain ⟨u,hu,B,hB,he⟩ := ih
    exact ⟨u,hu,Bᶜ,hB.compl,fun ω t => not_congr (he ω t)⟩
  | iUnion s _ ih =>
    choose u hu B hB he using ih
    let v : Ω → Code := fun ω k => u (Nat.unpair k).1 ω (Nat.unpair k).2
    let g : ℕ → Code × D → Code × D := fun n p => (fun k => p.1 (Nat.pair n k),p.2)
    have hg (n : ℕ) : Measurable (g n) := by
      exact (Measurable.of_eval fun k => (measurable_pi_apply (Nat.pair n k)).comp
        measurable_fst).prodMk measurable_snd
    refine ⟨v, Measurable.of_eval fun k => (measurable_pi_apply _).comp (hu _),
      ⋃ n, g n ⁻¹' B n, MeasurableSet.iUnion fun n => (hB n).preimage (hg n), ?_⟩
    intro ω t
    simp only [mem_iUnion,mem_preimage,he]
    simp [g,v,Nat.unpair_pair]

/-- The projection onto the complete finite measure space is measurable. -/
theorem project (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsComplete]
    {D : Type} [TopologicalSpace D] [PolishSpace D] [MeasurableSpace D] [BorelSpace D]
    {s : Set (Ω × D)} (hs : MeasurableSet s) :
    MeasurableSet {ω | ∃ t, (ω,t) ∈ s} := by
  obtain ⟨u,hu,B,hB,he⟩ := codeSet hs
  have ha : AnalyticSet (Prod.fst '' B) := hB.analyticSet_image measurable_fst
  have hn := analyticSet_nullMeasurableSet (μ := μ.map u) ha
  have h := (hn.preimage (hu.quasiMeasurePreserving μ)).measurable_of_complete
  suffices {ω | ∃ t, (ω,t) ∈ s} = u ⁻¹' (Prod.fst '' B) from this.symm ▸ h
  ext ω
  simp only [mem_ofPred_eq, he, mem_preimage, mem_image]
  exact ⟨fun ⟨t,ht⟩ => ⟨(u ω,t),ht,rfl⟩,fun ⟨(x,t),ht,hx⟩ => ⟨t, by simpa [← show x = u ω from hx] using ht⟩⟩

/-- Strict sublevels of the infimum are projections of strict sublevels of the integrand. -/
theorem minimumRule (μ : Measure Ω) : Shapiro.MeasurableInfimum μ := by
  intro _ _ D _ _ _ _ f hf _
  refine measurable_of_Iio fun c => ?_
  have h := project μ (hf (measurableSet_Iio (a := c)))
  simpa only [preimage,mem_Iio,mem_ofPred_eq,Function.uncurry,iInf_lt_iff] using h
end MeasurableProjection

namespace Shapiro

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of the infimum over a Polish decision space. -/
theorem measurableInfimum (μ : Measure Ω) : MeasurableInfimum μ :=
  MeasurableProjection.minimumRule μ

variable (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
include μ

theorem scalar' (f : Ω → ℝ → EReal)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) :=
  scalar (μ := μ) (measurableInfimum μ) f hm hl

theorem pair' (f : Ω → ℝ × ℝ → EReal)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) :=
  pair (μ := μ) (measurableInfimum μ) f hm hl

theorem nonnegativePair' (f : Ω → ℝ × ℝ → ℝ≥0∞)
    (hm : Measurable (Function.uncurry f)) (hl : ∀ ω, LowerSemicontinuous (f ω)) :
    Measurable (fun ω ↦ ⨅ t, f ω t) :=
  nonnegativePair (μ := μ) (measurableInfimum μ) f hm hl

end Shapiro
