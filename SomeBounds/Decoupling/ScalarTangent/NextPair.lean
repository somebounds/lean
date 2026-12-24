import SomeBounds.Decoupling.ScalarTangent.FreshPair

/-!
# A new draw from the joint law

A single seed supplies two independent uniforms. Use each to draw
from the same original one-step law. It suffices to check rectangles
since they determine finite measures on a product.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal
namespace SomeBounds.Decoupling.Tangent.Pair

abbrev seeds₂ := (volume : Measure I).prod (volume : Measure I)

theorem split_seed : ∃ ψ : I → I × I, MeasurePreserving ψ volume seeds₂ := by
  obtain ⟨ψ,hψ,he⟩ := seeds₂.exists_measurable_map_eq
  exact ⟨ψ,hψ,he⟩

variable {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℕ m} {d : ℕ → Ω → E} {F : ℕ → Ω → I → E}
  {ψ : I → I × I}

def repeatPair (ψ : I → I × I) (F : ℕ → Ω → I → E) (i : ℕ) (z : Ω × Seeds) (u : I) :=
  (F i z.1 (ψ u).1,F i z.1 (ψ u).2)

variable (h : ∀ i, Draw P (ℱ i) (d i) (F i))
include h

theorem exchange [IsProbabilityMeasure P] (hd : ∀ i, Measurable[ℱ (i+1)] (d i))
    (i : ℕ) {t : Set (Ω × Seeds)} (ht : MeasurableSet[enlarged ℱ i] t) :
    IdentDistrib (pair d F i) (Prod.swap ∘ pair d F i)
      ((P.prod uniforms).restrict t) ((P.prod uniforms).restrict t) := by
  have hm := (pair_meas h hd i).mono ((enlarged ℱ).le _) le_rfl
  refine ⟨hm.aemeasurable,(measurable_swap.comp hm).aemeasurable,?_⟩
  rw [← Measure.map_map measurable_swap hm]
  refine Measure.ext_prod fun {s r} hs hr => ?_
  rw [Measure.map_apply measurable_swap (hs.prod hr)]
  have he : Prod.swap ⁻¹' (s ×ˢ r) = r ×ˢ s := by
    ext x
    exact and_comm
  rw [he]
  rw [joint h hd i hs hr ht,joint h hd i hr hs ht]
  exact lintegral_congr fun z => mul_comm _ _

variable (hψ : MeasurePreserving ψ volume seeds₂)
include hψ

lemma repeat_meas (i : ℕ) :
    Measurable[(enlarged ℱ i).prod (inferInstance : MeasurableSpace I)]
      (uncurry (repeatPair ψ F i)) := by
  have x : Measurable[(enlarged ℱ i).prod (inferInstance : MeasurableSpace I),ℱ i]
      (fun z : (Ω × Seeds) × I => z.1.1) := measurable_fst.comp measurable_fst
  exact ((h i).meas.comp (x.prodMk (hψ.measurable.fst.comp measurable_snd))).prodMk
    ((h i).meas.comp (x.prodMk (hψ.measurable.snd.comp measurable_snd)))

lemma repeat_rect (i : ℕ) {s r : Set E} (hs : MeasurableSet s) (hr : MeasurableSet r)
    (z : Ω × Seeds) :
    volume (repeatPair ψ F i z ⁻¹' (s ×ˢ r)) = prob F i s z * prob F i r z := by
  let A := F i z.1 ⁻¹' s
  let B := F i z.1 ⁻¹' r
  have ha : MeasurableSet A := (h i).meas_section _ hs
  have hb : MeasurableSet B := (h i).meas_section _ hr
  change volume (ψ ⁻¹' (A ×ˢ B)) = volume A * volume B
  rw [← Measure.map_apply hψ.measurable (ha.prod hb),hψ.map_eq,seeds₂,Measure.prod_prod]

theorem draw [IsProbabilityMeasure P] (hd : ∀ i, Measurable[ℱ (i+1)] (d i)) (i : ℕ) :
    Draw (P.prod uniforms) (enlarged ℱ i) (pair d F i) (repeatPair ψ F i) := by
  refine ⟨repeat_meas h hψ i,?_⟩
  intro s t hs ht
  let μ := (P.prod uniforms).restrict t
  let g := uncurry (repeatPair ψ F i)
  have hg : Measurable g := (repeat_meas h hψ i).mono
    (MeasurableSpace.prod_mono ((enlarged ℱ).le _) le_rfl) le_rfl
  have hm := (pair_meas h hd i).mono ((enlarged ℱ).le _) le_rfl
  have aux (u : Set (E × E)) (hu : MeasurableSet u) :
      ((μ.prod volume).map g) u =
        ∫⁻ z in t, volume (repeatPair ψ F i z ⁻¹' u) ∂(P.prod uniforms) := by
    rw [Measure.map_apply hg hu,Measure.prod_apply (hg hu)]
    rfl
  have he : μ.map (pair d F i) = (μ.prod volume).map g := by
    refine Measure.ext_prod fun {A B} ha hb => ?_
    rw [aux _ (ha.prod hb)]
    exact (joint h hd i ha hb ht).trans (lintegral_congr fun z => (repeat_rect h hψ i ha hb z).symm)
  rw [← aux s hs,← he,Measure.map_apply hm hs]
  exact (Measure.restrict_apply (hm hs)).trans (congrArg (P.prod uniforms) (inter_comm _ _))

end SomeBounds.Decoupling.Tangent.Pair
end
