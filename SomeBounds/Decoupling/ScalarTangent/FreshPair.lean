import SomeBounds.Decoupling.CopyMean

/-!
# The next observation and its copy

Given the earlier observations and earlier seeds, the joint law is
the product of two copies of the one-step law. First condition on
the whole original outcome for the second coordinate. Then use
the original observation's conditional law for the first.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal

namespace SomeBounds.Decoupling.Tangent.Pair

lemma weight {X : Type*} {M : MeasurableSpace X} [m : MeasurableSpace X] {μ : Measure X}
    {p w : X → ℝ≥0∞} {B t : Set X} (hle : M ≤ m)
    (hp : Measurable[M] p) (hw : Measurable[M] w) (ht : MeasurableSet[M] t)
    (h : ∀ s, MeasurableSet[M] s → (∫⁻ x in s, p x ∂μ) = μ (s ∩ B)) :
    (∫⁻ x in t, p x * w x ∂μ) = ∫⁻ x in t ∩ B, w x ∂μ := by
  have hw' := hw.mono hle le_rfl
  have he : ((μ.restrict t).withDensity p).map w = (μ.restrict (t ∩ B)).map w := by
    ext s hs
    rw [Measure.map_apply hw' hs, Measure.map_apply hw' hs, withDensity_apply p (hw' hs),
      Measure.restrict_restrict (hw' hs), Measure.restrict_apply (hw' hs),
      h _ ((hw hs).inter ht),inter_assoc]
  have hi := congrArg (fun ρ : Measure ℝ≥0∞ => ∫⁻ y, id y ∂ρ) he
  rw [lintegral_map measurable_id hw',lintegral_map measurable_id hw'] at hi
  exact (lintegral_withDensity_eq_lintegral_mul _ (hp.mono hle le_rfl) hw').symm.trans hi

variable {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℕ m} {d : ℕ → Ω → E} {F : ℕ → Ω → I → E}

def pair (d : ℕ → Ω → E) (F : ℕ → Ω → I → E) (i : ℕ) (z : Ω × Seeds) :=
  (original d i z, copy F i z)

variable (h : ∀ i, Draw P (ℱ i) (d i) (F i))
include h

lemma seed_law (i : ℕ) {s : Set E} {t : Set (Ω × Seeds)}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hpast : ∀ ω, MeasurableSet[before i] (Prod.mk ω ⁻¹' t)) :
    (∫⁻ z in t, prob F i s z ∂(P.prod uniforms)) =
      (P.prod uniforms) (t ∩ copy F i ⁻¹' s) := by
  have hp := (prob_meas h i hs).mono ((enlarged ℱ).le _) le_rfl
  rw [← lintegral_indicator ht,lintegral_prod _ (hp.indicator ht).aemeasurable,
    Measure.prod_apply (ht.inter (copy_meas h i hs))]
  refine lintegral_congr fun ω => ?_
  have hw := hpast ω
  simp only [← indicator_comp_right]
  rw [lintegral_indicator (before_le i _ hw)]
  change (∫⁻ _ in Prod.mk ω ⁻¹' t, volume (F i ω ⁻¹' s) ∂uniforms) = _
  rw [setLIntegral_const,mul_comm]
  exact (fresh hw ((h i).meas_section ω hs)).symm

variable (hd : ∀ i, Measurable[ℱ (i+1)] (d i))
include hd

lemma pair_meas (i : ℕ) : Measurable[enlarged ℱ (i+1)] (pair d F i) :=
  (original_meas hd i).prodMk (draw_meas (h i))

lemma rectangle [IsProbabilityMeasure P] (i : ℕ) {s r : Set E} {t : Set (Ω × Seeds)}
    (hs : MeasurableSet s) (hr : MeasurableSet r) (ht : MeasurableSet[enlarged ℱ i] t) :
    (∫⁻ z in t, prob F i s z * prob F i r z ∂(P.prod uniforms)) =
      (P.prod uniforms) (t ∩ pair d F i ⁻¹' (s ×ˢ r)) := by
  have hu := (original_meas hd i).mono ((enlarged ℱ).le _) le_rfl
  rw [weight (μ := P.prod uniforms) (B := original d i ⁻¹' s) ((enlarged ℱ).le _) (prob_meas h i hs) (prob_meas h i hr) ht
    (fun _ hx => original_law h hd i hs hx)]
  have hpast (ω) : MeasurableSet[before i] (Prod.mk ω ⁻¹' (t ∩ original d i ⁻¹' s)) :=
    (show MeasurableSet[before i] (Prod.mk ω ⁻¹' t) from measurable_prodMk_left ht).inter
      (show MeasurableSet[before i] ((fun _ : Seeds => d i ω) ⁻¹' s) from measurable_const hs)
  rw [seed_law h i hr (((enlarged ℱ).le i _ ht).inter (hu hs)) hpast,inter_assoc]
  rfl

lemma joint [IsProbabilityMeasure P] (i : ℕ) {s r : Set E} {t : Set (Ω × Seeds)}
    (hs : MeasurableSet s) (hr : MeasurableSet r) (ht : MeasurableSet[enlarged ℱ i] t) :
    (((P.prod uniforms).restrict t).map (pair d F i)) (s ×ˢ r) =
      ∫⁻ z in t, prob F i s z * prob F i r z ∂(P.prod uniforms) := by
  have hm := (pair_meas h hd i).mono ((enlarged ℱ).le _) le_rfl
  rw [Measure.map_apply hm (hs.prod hr),Measure.restrict_apply (hm (hs.prod hr)),
    inter_comm _ t,rectangle h hd i hs hr ht]

end SomeBounds.Decoupling.Tangent.Pair
end
