import SomeBounds.Decoupling.TangentLaw

/-! Integrable tests bridge the construction to the variance comparison. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.Tangent
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
  {d : ℕ → Ω → E} {F : ℕ → Ω → I → E}

def average (W : Ω × Seeds → ℝ) (z : Ω × Seeds) := ∫ u, W (z.1,u) ∂uniforms

lemma average_meas {M : MeasurableSpace Ω} {W : Ω × Seeds → ℝ}
    (hm : Measurable[M.prod (inferInstance : MeasurableSpace Seeds)] W) :
    Measurable[M] (fun ω => ∫ u, W (ω,u) ∂uniforms) := by
  let _ : MeasurableSpace Ω := M
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma average_cond {W : Ω × Seeds → ℝ} (hW : Integrable W (P.prod uniforms))
    {L : MeasurableSpace (Ω × Seeds)} (hle : L ≤ m.prod (inferInstance : MeasurableSpace Seeds))
    (hm : Measurable[L] (average W))
    (ht : ∀ t, MeasurableSet[L] t → ∀ ω : Ω,
      (∫ u in Prod.mk ω ⁻¹' t, W (ω,u) ∂uniforms) =
        uniforms.real (Prod.mk ω ⁻¹' t) * ∫ u, W (ω,u) ∂uniforms) :
    average W =ᵐ[P.prod uniforms] (P.prod uniforms)[W | L] := by
  have ha : Integrable (average W) (P.prod uniforms) := hW.integral_prod_left.comp_fst uniforms
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hW (fun _ _ _ => ha.integrableOn)
    (fun t h _ => ?_) hm.aestronglyMeasurable
  have ht' := hle t h
  rw [← integral_indicator ht',← integral_indicator ht',
    integral_prod _ (ha.indicator ht'),integral_prod _ (hW.indicator ht')]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [← indicator_comp_right]
  rw [integral_indicator (measurable_prodMk_left ht'),
    integral_indicator (measurable_prodMk_left ht')]
  change (∫ _ in Prod.mk ω ⁻¹' t, (∫ u, W (ω,u) ∂uniforms) ∂uniforms) = _
  rw [setIntegral_const,smul_eq_mul]
  exact (ht t h ω).symm

lemma given_le : given m ≤ (inferInstance : MeasurableSpace (Ω × Seeds)) :=
  measurable_fst.comap_le

lemma average_given {W : Ω × Seeds → ℝ} (hm : Measurable W)
    (hW : Integrable W (P.prod uniforms)) :
    average W =ᵐ[P.prod uniforms] (P.prod uniforms)[W | given m] := by
  refine average_cond hW given_le
    (hm.stronglyMeasurable.integral_prod_right'.measurable.comp
      (Measurable.of_comap_le le_rfl)) ?_
  rintro _ ⟨s,_,rfl⟩ ω
  by_cases h : ω ∈ s
  · have eq : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' s : Set (Ω × Seeds)) = univ := by ext; simp [h]
    rw [eq,setIntegral_univ,probReal_univ,one_mul]
  · have eq : Prod.mk ω ⁻¹' (Prod.fst ⁻¹' s : Set (Ω × Seeds)) = ∅ := by ext; simp [h]
    simp [eq]

lemma coord_indep (i : ℕ) : Indep (before i) (coord i) uniforms := by
  refine (Indep_iff _ _ _).mpr ?_
  intro A B hA hB
  obtain ⟨s,hs,rfl⟩ := hB
  have hm : uniforms.map (fun u : Seeds => u i) = volume :=
    Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) i
  have he : uniforms ((fun u : Seeds => u i) ⁻¹' s) = volume s := by
    rw [← Measure.map_apply (measurable_pi_apply i) hs,hm]
  rw [he]
  exact fresh hA hs

variable (h : ∀ i, Draw P (ℱ i) (d i) (F i))
include h

omit [IsProbabilityMeasure P] in
lemma copy_meas (i : ℕ) : Measurable (copy F i) :=
  (draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl

lemma average_past (i : ℕ) {f : E → ℝ} (hf : Measurable f)
    (hi : Integrable (f ∘ copy F i) (P.prod uniforms)) :
    average (f ∘ copy F i) =ᵐ[P.prod uniforms]
      (P.prod uniforms)[f ∘ copy F i | enlarged ℱ i] := by
  have hm : Measurable[(ℱ i).prod (inferInstance : MeasurableSpace Seeds)] (f ∘ copy F i) :=
    hf.comp ((h i).meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  refine average_cond hi ((enlarged ℱ).le _)
    ((average_meas hm).comp measurable_fst) ?_
  intro t ht ω
  have hu : MeasurableSet[before i] (Prod.mk ω ⁻¹' t) := measurable_prodMk_left ht
  exact (coord_indep i).setIntegral_eq_mul (before_le i)
    (X := fun u : Seeds => u i) (f := f ∘ F i ω)
    (measurable_pi_apply i).aemeasurable hu (hf.comp ((h i).meas_section ω)).aestronglyMeasurable

lemma test_law (hd : ∀ i, Measurable[ℱ (i+1)] (d i))
    (i : ℕ) {f : E → ℝ} (hf : Measurable f)
    (hi : Integrable (f ∘ original d i) (P.prod uniforms))
    (hj : Integrable (f ∘ copy F i) (P.prod uniforms)) :
    (P.prod uniforms)[f ∘ original d i | enlarged ℱ i] =ᵐ[P.prod uniforms]
      (P.prod uniforms)[f ∘ copy F i | enlarged ℱ i] ∧
    (P.prod uniforms)[f ∘ copy F i | enlarged ℱ i] =ᵐ[P.prod uniforms]
      (P.prod uniforms)[f ∘ copy F i | given m] := by
  refine ⟨?_,(average_past h i hf hj).symm.trans (average_given (hf.comp (copy_meas h i)) hj)⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq ((enlarged ℱ).le i) hj
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro t ht _
  rw [setIntegral_condExp ((enlarged ℱ).le _) hi ht]
  have he : IdentDistrib (original d i) (copy F i)
      ((P.prod uniforms).restrict t) ((P.prod uniforms).restrict t) := by
    have m1 := (original_meas hd i).mono ((enlarged ℱ).le _) le_rfl
    have m2 := copy_meas h i
    refine ⟨m1.aemeasurable,m2.aemeasurable,?_⟩
    ext s hs
    rw [Measure.map_apply m1 hs,Measure.map_apply m2 hs,Measure.restrict_apply (m1 hs),
      Measure.restrict_apply (m2 hs),inter_comm _ t,inter_comm _ t,
      ← original_law h hd i hs ht,← copy_law h i hs ht]
  exact (he.comp hf).integral_eq

lemma factor (i j : ℕ) (hne : i ≠ j) {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hi : MemLp (f ∘ copy F i) 2 (P.prod uniforms))
    (hj : MemLp (g ∘ copy F j) 2 (P.prod uniforms)) :
    (P.prod uniforms)[(f ∘ copy F i) * (g ∘ copy F j) | given m] =ᵐ[P.prod uniforms]
      (P.prod uniforms)[f ∘ copy F i | given m] * (P.prod uniforms)[g ∘ copy F j | given m] := by
  have mf := hf.comp (copy_meas h i)
  have mg := hg.comp (copy_meas h j)
  refine (average_given (mf.mul mg) (hi.integrable_mul hj)).symm.trans ?_
  refine Filter.EventuallyEq.trans ?_ ((average_given mf (hi.integrable (by norm_num))).mul
    (average_given mg (hj.integrable (by norm_num))))
  refine ae_of_all _ fun z => ?_
  have hu : iIndepFun (fun n (u : Seeds) => F n z.1 (u n)) uniforms :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
      (X := fun n => F n z.1) fun n => (h n).meas_section z.1
  exact ((hu.indepFun hne).comp hf hg).integral_fun_mul_eq_mul_integral
    ((hf.comp ((h i).meas_section z.1)).comp (measurable_pi_apply i)).aestronglyMeasurable
    ((hg.comp ((h j).meas_section z.1)).comp (measurable_pi_apply j)).aestronglyMeasurable

end SomeBounds.Decoupling.Tangent
end
