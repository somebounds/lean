import SomeBounds.Decoupling.Products
import SomeBounds.Decoupling.TangentLaw

/-! Nonnegative measurable tests of the tangent sequence, including exponentials. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal

namespace SomeBounds.Decoupling.Products
open Tangent

variable {Ω E : Type*} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℕ m} {d : ℕ → Ω → E} {F : ℕ → Ω → I → E}

lemma weighted {L : MeasurableSpace Ω} (hle : L ≤ m) {f g : Ω → ℝ≥0∞}
    (hf : Measurable[m] f) (hg : Measurable[m] g)
    (he : ∀ t, MeasurableSet[L] t → (∫⁻ ω in t, f ω ∂P) = ∫⁻ ω in t, g ω ∂P)
    {w : Ω → ℝ≥0∞} (hw : Measurable[L] w) :
    (∫⁻ ω, w ω * f ω ∂P) = ∫⁻ ω, w ω * g ω ∂P := by
  have ht : (P.withDensity f).trim hle = (P.withDensity g).trim hle := by
    ext t hs
    rw [trim_measurableSet_eq hle hs,trim_measurableSet_eq hle hs,
      withDensity_apply _ (hle t hs), withDensity_apply _ (hle t hs), he t hs]
  have hm := hw.mono hle le_rfl
  have eq := congrArg (fun μ : @Measure Ω L => ∫⁻ ω, w ω ∂μ) ht
  simp only [lintegral_trim hle hw,lintegral_withDensity_eq_lintegral_mul _ hf hm,
    lintegral_withDensity_eq_lintegral_mul _ hg hm,Pi.mul_apply] at eq
  simpa only [mul_comm] using eq

def mean (F : ℕ → Ω → I → E) (g : ℕ → E → ℝ≥0∞) (i : ℕ) (ω : Ω) :=
  ∫⁻ u, g i (F i ω u)

variable (h : ∀ i, Draw P (ℱ i) (d i) (F i))
  (hd : ∀ i, Measurable[ℱ (i+1)] (d i))
  {g : ℕ → E → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
include h hg

lemma mean_meas (i : ℕ) : Measurable[ℱ i] (mean F g i) := by
  let _ : MeasurableSpace Ω := ℱ i
  exact ((hg i).comp (h i).meas).lintegral_prod_right'

include hd in
theorem predict_draw : Predict P ℱ (fun i => g i ∘ d i) (mean F g) := by
  refine ⟨fun i => (hg i).comp (hd i),mean_meas h hg,?_⟩
  intro i w hw
  have hX := (hd i).mono (ℱ.le _) le_rfl
  refine weighted (ℱ.le i) ((hg i).comp hX)
    ((mean_meas h hg i).mono (ℱ.le _) le_rfl) (fun t ht => ?_) hw
  have hF : Measurable (uncurry (F i)) :=
    (h i).meas.mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl
  have he : (P.restrict t).map (d i) =
      ((P.restrict t).prod (volume : Measure I)).map (uncurry (F i)) := by
    ext s hs
    rw [Measure.map_apply hX hs,Measure.map_apply hF hs,Measure.restrict_apply (hX hs),
      inter_comm,Measure.prod_apply (hF hs)]
    exact ((h i).law hs ht).symm
  have eq := congrArg (fun μ : Measure E => ∫⁻ y, g i y ∂μ) he
  rw [lintegral_map (hg i) hX,lintegral_map (hg i) hF] at eq
  exact eq.trans (lintegral_prod _ ((hg i).comp hF).aemeasurable)

lemma draw_product (n : ℕ) :
    (∫⁻ z, prefixProduct (fun i => g i ∘ copy F i) n z ∂P.prod uniforms) =
      ∫⁻ ω, prefixProduct (mean F g) n ω ∂P := by
  have hm : Measurable (prefixProduct (fun i => g i ∘ copy F i) n) :=
    Finset.measurable_fun_prod (Finset.range n) fun i _ =>
      (hg i).comp ((draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun ω => ?_
  let Y := fun i (u : Seeds) => g i (F i ω (u i))
  have hi : iIndepFun Y uniforms :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
      (X := fun i => g i ∘ F i ω) fun i => (hg i).comp ((h i).meas_section ω)
  have hy (i) : Measurable (Y i) :=
    ((hg i).comp ((h i).meas_section ω)).comp (measurable_pi_apply i)
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) Y hi hy).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : uniforms.map (fun u : Seeds => u i) = volume :=
    Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) i
  have eq := lintegral_map (μ := uniforms) ((hg i).comp ((h i).meas_section ω))
    (measurable_pi_apply i)
  rw [he] at eq
  exact eq.symm

variable [IsProbabilityMeasure P]
include hd

theorem split_product (n : ℕ) :
    (∫⁻ ω, prefixProduct (fun i => g i ∘ d i) n ω ^ (1/2 : ℝ) ∂P) ≤
      (∫⁻ z, prefixProduct (fun i => g i ∘ copy F i) n z ∂P.prod uniforms) ^ (1/2 : ℝ) := by
  rw [draw_product h hg]
  exact comparison (predict_draw h hd hg) n

end SomeBounds.Decoupling.Products
end
