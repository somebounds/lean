import SomeBounds.Decoupling.Draws

/-! Tangency and conditional independence on the extension. We test laws on every
measurable target set and every event in the relevant conditioning sigma-algebra. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal

namespace SomeBounds.Decoupling.Tangent
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℕ m}
  {d : ℕ → Ω → E} {F : ℕ → Ω → I → E}

def original (d : ℕ → Ω → E) (i : ℕ) (z : Ω × Seeds) := d i z.1
def copy (F : ℕ → Ω → I → E) (i : ℕ) (z : Ω × Seeds) := F i z.1 (z.2 i)
abbrev given (m : MeasurableSpace Ω) := m.comap (Prod.fst : Ω × Seeds → Ω)
def prob (F : ℕ → Ω → I → E) (i : ℕ) (s : Set E) (z : Ω × Seeds) :=
  volume (F i z.1 ⁻¹' s)

lemma marginal (P : Measure Ω) : (P.prod uniforms).map Prod.fst = P := by
  simp

lemma original_meas (hd : ∀ i, Measurable[ℱ (i+1)] (d i)) (i : ℕ) :
    Measurable[enlarged ℱ (i+1)] (original d i) :=
  (hd i).comp measurable_fst

variable (h : ∀ i, Draw P (ℱ i) (d i) (F i))
include h

lemma prob_meas (i : ℕ) {s : Set E} (hs : MeasurableSet s) :
    Measurable[enlarged ℱ i] (prob F i s) :=
  ((h i).meas_prob hs).comp measurable_fst

lemma given_meas (i : ℕ) {s : Set E} (hs : MeasurableSet s) :
    Measurable[given m] (prob F i s) :=
  (((h i).meas_prob hs).mono (ℱ.le _) le_rfl).comp (Measurable.of_comap_le le_rfl)

/-- Enlarging the history by independent random seeds does not change the law. -/
lemma original_law [IsProbabilityMeasure P] (hd : ∀ i, Measurable[ℱ (i+1)] (d i))
    (i : ℕ) {s : Set E} {t : Set (Ω × Seeds)}
    (hs : MeasurableSet s) (ht : MeasurableSet[enlarged ℱ i] t) :
    (∫⁻ z in t, prob F i s z ∂(P.prod uniforms)) =
      (P.prod uniforms) (t ∩ original d i ⁻¹' s) := by
  have ht' := (enlarged ℱ).le i t ht
  have he := ((original_meas hd i).mono ((enlarged ℱ).le _) le_rfl) hs
  have hp := (prob_meas h i hs).mono ((enlarged ℱ).le _) le_rfl
  rw [← lintegral_indicator ht',lintegral_prod_symm' _ (hp.indicator ht'),
    Measure.prod_apply_symm (ht'.inter he)]
  refine lintegral_congr fun u => ?_
  have hu : MeasurableSet[ℱ i] ((fun ω => (ω,u)) ⁻¹' t) := measurable_prodMk_right ht
  have eq (ω : Ω) : t.indicator (prob F i s) (ω,u) =
      ((fun x => (x,u)) ⁻¹' t).indicator (fun x => prob F i s (x,u)) ω := by
    by_cases hx : (ω,u) ∈ t <;> simp [Set.indicator,Set.mem_preimage,hx]
  simp_rw [eq]
  rw [lintegral_indicator (ℱ.le _ _ hu)]
  exact (h i).law hs hu

/-- A new seed is independent of all earlier seeds at each fixed original outcome. -/
lemma copy_law (i : ℕ) {s : Set E} {t : Set (Ω × Seeds)}
    (hs : MeasurableSet s) (ht : MeasurableSet[enlarged ℱ i] t) :
    (∫⁻ z in t, prob F i s z ∂(P.prod uniforms)) =
      (P.prod uniforms) (t ∩ copy F i ⁻¹' s) := by
  have ht' := (enlarged ℱ).le i t ht
  have he : MeasurableSet (copy F i ⁻¹' s) := ((draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl) hs
  have hp := (prob_meas h i hs).mono ((enlarged ℱ).le _) le_rfl
  rw [← lintegral_indicator ht',lintegral_prod _ (hp.indicator ht').aemeasurable,
    Measure.prod_apply (ht'.inter he)]
  refine lintegral_congr fun ω => ?_
  have hw : MeasurableSet[before i] (Prod.mk ω ⁻¹' t) := measurable_prodMk_left ht
  simp only [← indicator_comp_right]
  rw [lintegral_indicator (before_le i _ hw)]
  change (∫⁻ _ in Prod.mk ω ⁻¹' t, volume (F i ω ⁻¹' s) ∂uniforms) = _
  rw [setLIntegral_const,mul_comm]
  exact (fresh hw ((h i).meas_section ω hs)).symm

/-- Given the entire original outcome the copies are independent with the specified laws. -/
lemma conditional_product (S : Finset ℕ) {s : ℕ → Set E} {t : Set (Ω × Seeds)}
    (hs : ∀ i ∈ S, MeasurableSet (s i)) (ht : MeasurableSet[given m] t) :
    (∫⁻ z in t, ∏ i ∈ S, prob F i (s i) z ∂(P.prod uniforms)) =
      (P.prod uniforms) (t ∩ ⋂ i ∈ S, copy F i ⁻¹' s i) := by
  obtain ⟨A,hA,rfl⟩ := ht
  have he : MeasurableSet (⋂ i ∈ S, copy F i ⁻¹' s i) :=
    S.measurableSet_biInter fun i hi =>
      ((draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl) (hs i hi)
  have hp : Measurable (fun z => ∏ i ∈ S, prob F i (s i) z) :=
    Finset.measurable_fun_prod S fun i hi =>
      (prob_meas h i (hs i hi)).mono ((enlarged ℱ).le _) le_rfl
  rw [← lintegral_indicator (measurable_fst hA),
    lintegral_prod _ (hp.indicator (measurable_fst hA)).aemeasurable,
    Measure.prod_apply ((measurable_fst hA).inter he)]
  refine lintegral_congr fun ω => ?_
  by_cases ha : ω ∈ A
  · have hu : iIndepFun (fun i (u : Seeds) => F i ω (u i)) uniforms :=
      iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
        (X := fun i => F i ω) fun i => (h i).meas_section ω
    have hmap (i : ℕ) (hi : i ∈ S) :
        uniforms ((fun u : Seeds => F i ω (u i)) ⁻¹' s i) = volume (F i ω ⁻¹' s i) := by
      have hm : uniforms.map (fun u : Seeds => u i) = volume :=
        Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) i
      change uniforms ((fun u : Seeds => u i) ⁻¹' (F i ω ⁻¹' s i)) = _
      rw [← Measure.map_apply (measurable_pi_apply i) ((h i).meas_section ω (hs i hi)),hm]
    have hsec : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' A ∩ ⋂ i ∈ S, copy F i ⁻¹' s i) =
        ⋂ i ∈ S, (fun u : Seeds => F i ω (u i)) ⁻¹' s i := by
      ext u; simp [copy,ha]
    rw [hsec,hu.measure_inter_preimage_eq_mul S hs,Finset.prod_congr rfl hmap]
    simp [Set.indicator,ha,prob]
  · have hsec : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' A ∩ ⋂ i ∈ S, copy F i ⁻¹' s i) = ∅ := by
      ext u; simp [ha]
    rw [hsec]
    simp [Set.indicator,ha]

lemma given_law (i : ℕ) {s : Set E} {t : Set (Ω × Seeds)}
    (hs : MeasurableSet s) (ht : MeasurableSet[given m] t) :
    (∫⁻ z in t, prob F i s z ∂(P.prod uniforms)) =
      (P.prod uniforms) (t ∩ copy F i ⁻¹' s) := by
  simpa using conditional_product h {i} (s := fun _ => s) (fun _ _ => hs) ht

omit h in
theorem construct [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E]
    (hd : ∀ i, Measurable[ℱ (i+1)] (d i)) :
    ∃ F : ℕ → Ω → I → E, (∀ i, Draw P (ℱ i) (d i) (F i)) ∧
      (∀ i, Measurable[enlarged ℱ (i+1)] (original d i)) ∧
      (∀ i, Measurable[enlarged ℱ (i+1)] (copy F i)) := by
  choose F hF using fun i => exists_draw (P := P) (ℱ.le i) ((hd i).mono (ℱ.le _) le_rfl)
  exact ⟨F,hF,original_meas hd,fun i => draw_meas (hF i)⟩

end SomeBounds.Decoupling.Tangent
end
