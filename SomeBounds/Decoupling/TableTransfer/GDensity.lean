import SomeBounds.Vendor.SLT.GaussianLipConcen
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product density of translated Gaussian coordinates
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {I : Type*} [Fintype I]

def shifted (u : I → ℝ) := Measure.pi (fun i => gaussianReal (u i) 1)
def dx (I : Type*) [Fintype I] := Measure.pi (fun _ : I => (volume : Measure ℝ))
def pdf (u z : I → ℝ) := ∏ i, gaussianPDFReal (u i) 1 (z i)

lemma pdf_nn (u z : I → ℝ) : 0 ≤ pdf u z :=
  prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma pdf_meas (u : I → ℝ) : Measurable (pdf u) := by
  unfold pdf
  fun_prop

lemma restrict_pdf {s : I → Set ℝ} (u z : I → ℝ) :
    (Set.univ.pi s).indicator (pdf u) z =
      ∏ i, (s i).indicator (gaussianPDFReal (u i) 1) (z i) := by
  by_cases h : ∀ i, z i ∈ s i
  · rw [Set.indicator_of_mem (show z ∈ Set.univ.pi s from fun i _ => h i)]
    exact prod_congr rfl fun i _ => (Set.indicator_of_mem (h i) _).symm
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [Set.indicator_of_notMem (show z ∉ Set.univ.pi s from fun h => hi (h i (Set.mem_univ _)))]
  exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm

lemma one_pdf (a : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    ENNReal.ofReal (∫ x, s.indicator (gaussianPDFReal a 1) x) = gaussianReal a 1 s := by
  rw [ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal a 1).indicator hs)
    (ae_of_all _ (Set.indicator_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)),
    gaussianReal_apply a one_ne_zero,← lintegral_indicator hs]
  exact lintegral_congr (fun x => by
    by_cases hx : x ∈ s <;> simp [hx,gaussianPDF])

lemma pi_density (u : I → ℝ) :
    shifted u = (dx I).withDensity (fun z => ENNReal.ofReal (pdf u z)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let f (i : I) := (s i).indicator (gaussianPDFReal (u i) 1)
  have hi : Integrable (fun z : I → ℝ => ∏ i, f i (z i)) (dx I) :=
    Integrable.fintype_prod_dep (f := f) (μ := fun _ => volume)
      (fun i => (integrable_gaussianPDFReal _ _).indicator (hs i))
  have hn (i : I) (x : ℝ) : 0 ≤ f i x :=
    Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _
  have he : (Set.univ.pi s).indicator (fun z => ENNReal.ofReal (pdf u z)) =
      fun z => ENNReal.ofReal (∏ i, f i (z i)) := by
    funext z
    unfold f
    rw [← restrict_pdf]
    by_cases hz : z ∈ Set.univ.pi s <;> simp [hz]
  rw [he,← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => prod_nonneg fun i _ => hn i _)]
  unfold dx
  rw [integral_fintype_prod_eq_prod f,ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (hn i))]
  exact prod_congr rfl fun i _ => one_pdf (u i) (s i) (hs i)

end SomeBounds.Decoupling.Contraction
end
