import Mathlib

/-! Realization of next-step laws by independent uniforms on a product extension. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal

namespace SomeBounds.Decoupling.Tangent

abbrev Seeds := ℕ → I
def uniforms : Measure Seeds := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))

instance prob_uniforms : IsProbabilityMeasure uniforms := by unfold uniforms; infer_instance

abbrev coord (i : ℕ) : MeasurableSpace Seeds :=
  (inferInstance : MeasurableSpace I).comap (fun u : Seeds => u i)

lemma coord_le (i : ℕ) : coord i ≤ (inferInstance : MeasurableSpace Seeds) :=
  (measurable_pi_apply i).comap_le

abbrev before (n : ℕ) : MeasurableSpace Seeds := ⨆ i ∈ Iio n, coord i

lemma before_le (n : ℕ) : before n ≤ (inferInstance : MeasurableSpace Seeds) :=
  iSup₂_le fun i _ => coord_le i

lemma fresh {n : ℕ} {A : Set Seeds} (hA : MeasurableSet[before n] A)
    {B : Set I} (hB : MeasurableSet B) :
    uniforms (A ∩ (fun u : Seeds => u n) ⁻¹' B) = uniforms A * volume B := by
  have hu : iIndepFun (fun i (u : Seeds) => u i) uniforms :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
      (X := fun _ => id) fun _ => measurable_id
  have h := indep_iSup_of_disjoint coord_le hu.iIndep
    (show Disjoint (Iio n) {n} by simp)
  have hc : MeasurableSet[coord n] ((fun u : Seeds => u n) ⁻¹' B) := ⟨B,hB,rfl⟩
  have hle : coord n ≤ ⨆ i ∈ ({n} : Set ℕ), coord i :=
    le_iSup₂_of_le n (mem_singleton n) le_rfl
  have he := (Indep_iff _ _ _).mp h _ _ hA (hle _ hc)
  have hm : uniforms.map (fun u : Seeds => u n) = volume :=
    Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) n
  rw [he,← Measure.map_apply (measurable_pi_apply n) hB,hm]

variable {Ω E : Type*} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]

def enlarged (ℱ : Filtration ℕ m) : Filtration ℕ (inferInstance : MeasurableSpace (Ω × Seeds)) where
  seq n := (ℱ n).prod (before n)
  mono' _ _ h := MeasurableSpace.prod_mono (ℱ.mono h) (iSup₂_le fun i hi =>
    le_iSup₂_of_le i (mem_Iio.mpr ((mem_Iio.mp hi).trans_le h)) le_rfl)
  le' n := MeasurableSpace.prod_mono (ℱ.le n) (before_le n)

structure Draw (P : Measure Ω) (M : MeasurableSpace Ω) (d : Ω → E) (F : Ω → I → E) : Prop where
  meas : Measurable[M.prod (inferInstance : MeasurableSpace I)] (uncurry F)
  law : ∀ {s : Set E} {t : Set Ω}, MeasurableSet s → MeasurableSet[M] t →
    (∫⁻ ω in t, volume (F ω ⁻¹' s) ∂P) = P (t ∩ d ⁻¹' s)

variable {P : Measure Ω} {M : MeasurableSpace Ω} {d : Ω → E} {F : Ω → I → E}

lemma Draw.meas_section (h : Draw P M d F) (ω : Ω) : Measurable (F ω) :=
  h.meas.of_uncurry_left

lemma Draw.meas_prob (h : Draw P M d F) {s : Set E} (hs : MeasurableSet s) :
    Measurable[M] (fun ω => volume (F ω ⁻¹' s)) :=
  measurable_measure_prodMk_left (ν := (volume : Measure I)) (h.meas hs)

lemma exists_draw [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure P]
    (hle : M ≤ m) (hd : Measurable[m] d) : ∃ F, Draw P M d F := by
  let κ : @Kernel Ω E M mE := condDistrib d id P
  have hκ : IsMarkovKernel κ := by unfold κ; infer_instance
  obtain ⟨F,hF,hmap⟩ := κ.exists_measurable_map_eq_unitInterval
  refine ⟨F,hF,?_⟩
  intro s t hs ht
  have hp (ω : Ω) : volume (F ω ⁻¹' s) = κ ω s := by
    rw [← hmap,Measure.map_apply hF.of_uncurry_left hs]
  simp_rw [hp]
  exact setLIntegral_preimage_condDistrib (mα := m) (mβ := M) (X := id) (μ := P) (Y := d)
    (show Measurable[m,M] (id : Ω → Ω) from fun _ h => hle _ h) (hd.aemeasurable (μ := P)) hs ht

lemma draw_meas {ℱ : Filtration ℕ m} {i : ℕ} (h : Draw P (ℱ i) d F) :
    Measurable[enlarged ℱ (i+1)] (fun z : Ω × Seeds => F z.1 (z.2 i)) := by
  have he : Measurable[before (i+1)] (fun u : Seeds => u i) :=
    Measurable.of_comap_le (le_iSup₂_of_le i (mem_Iio.mpr (Nat.lt_succ_self i))
      (show coord i ≤ coord i from le_rfl))
  have hf : Measurable[enlarged ℱ (i+1), ℱ i] (Prod.fst : Ω × Seeds → Ω) :=
    measurable_fst.mono le_rfl (ℱ.mono (Nat.le_succ i))
  exact h.meas.comp (hf.prodMk (he.comp measurable_snd))

end SomeBounds.Decoupling.Tangent
end
