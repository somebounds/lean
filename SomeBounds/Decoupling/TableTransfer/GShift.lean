import SomeBounds.Decoupling.TableTransfer.GDensity

/-!
# A lower bound for translating a symmetric event
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {I : Type*} [Fintype I]

def energy (u : I → ℝ) := ∑ i, (u i)^2

lemma pdf_single (a x : ℝ) :
    gaussianPDFReal a 1 x = gaussianPDFReal 0 1 x * Real.exp (x*a - a^2/2) := by
  simp only [gaussianPDFReal_def,sub_zero,mul_assoc,← Real.exp_add]
  congr 2
  push_cast
  ring

lemma pdf_translate (u z : I → ℝ) :
    pdf u z = pdf 0 z * Real.exp (-(energy u)/2) * Real.exp (∑ i, z i * u i) := by
  unfold pdf energy
  simp only [Pi.zero_apply]
  have h (i : I) : gaussianPDFReal (u i) 1 (z i) =
      gaussianPDFReal 0 1 (z i) * Real.exp (z i * u i - (u i)^2/2) := pdf_single _ _
  rw [show (∏ i, gaussianPDFReal (u i) 1 (z i)) = _ from
    prod_congr rfl (fun i _ => h i),
    prod_mul_distrib,← Real.exp_sum,sum_sub_distrib,← Finset.sum_div]
  rw [mul_assoc,← Real.exp_add,neg_div,sub_eq_add_neg,add_comm]

lemma pdf_pair (u z : I → ℝ) :
    (2*Real.exp (-(energy u)/2))*pdf 0 z ≤ pdf u z + pdf (-u) z := by
  have he : energy (-u) = energy u := by simp [energy]
  rw [pdf_translate u z,pdf_translate (-u) z,he]
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib]
  have h : 2 ≤ Real.exp (∑ i, z i * u i) + Real.exp (-(∑ i, z i * u i)) := by
    linarith only [Real.add_one_le_exp (∑ i, z i * u i),Real.add_one_le_exp (-(∑ i, z i * u i))]
  rw [← mul_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (mul_nonneg
    (pdf_nn _ _) (Real.exp_pos _).le))
  ring

lemma shift_pair (u : I → ℝ) {K : Set (I → ℝ)} (hk : MeasurableSet K) :
    2*Real.exp (-(energy u)/2) * (shifted 0).real K ≤
      (shifted u).real K + (shifted (-u)).real K := by
  let c := 2*Real.exp (-(energy u)/2)
  have he : ENNReal.ofReal c * shifted 0 K ≤ shifted u K + shifted (-u) K := by
    simp only [pi_density,withDensity_apply _ hk]
    rw [← lintegral_const_mul _ (pdf_meas 0).ennreal_ofReal,
      ← lintegral_add_left (pdf_meas u).ennreal_ofReal]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ c by unfold c; positivity),
      ← ENNReal.ofReal_add (pdf_nn _ _) (pdf_nn _ _)]
    exact ENNReal.ofReal_le_ofReal (pdf_pair u z)
  have hu : IsProbabilityMeasure (shifted u) := by unfold shifted; infer_instance
  have hv : IsProbabilityMeasure (shifted (-u)) := by unfold shifted; infer_instance
  have ht := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ c by unfold c; positivity)] at ht
  exact ht

lemma translate_law (u : I → ℝ) :
    MeasurePreserving (fun z : I → ℝ => z+u) (shifted 0) (shifted u) := by
  refine measurePreserving_pi _ _ (f := fun i x => x + u i) ?_
  intro i
  exact ⟨by fun_prop,by simp [gaussianReal_map_add_const]⟩

lemma symmetric_shift (u : I → ℝ) {K : Set (I → ℝ)} (hk : MeasurableSet K)
    (hs : ∀ z ∈ K, -z ∈ K) : (shifted u).real K = (shifted (-u)).real K := by
  have h : MeasurePreserving (fun z : I → ℝ => -z) (shifted u) (shifted (-u)) := by
    refine measurePreserving_pi _ _ (f := fun _ x => -x) ?_
    intro i
    exact ⟨by fun_prop,by simp [gaussianReal_map_neg]⟩
  have he : (fun z : I → ℝ => -z) ⁻¹' K = K := by
    ext z
    exact ⟨fun hz => by simpa using hs (-z) hz,hs z⟩
  rw [← h.measureReal_preimage hk.nullMeasurableSet,he]

theorem shift_lower (u : I → ℝ) {K V : Set (I → ℝ)} (hk : MeasurableSet K)
    (hs : ∀ z ∈ K, -z ∈ K) (hi : ∀ z ∈ K, z+u ∈ V) :
    Real.exp (-(energy u)/2) * (shifted 0).real K ≤ (shifted 0).real V := by
  have he := shift_pair u hk
  rw [symmetric_shift u hk hs] at he
  have hm := (translate_law (-u)).measureReal_preimage hk.nullMeasurableSet
  have hp : IsProbabilityMeasure (shifted (0 : I → ℝ)) := by unfold shifted; infer_instance
  have hh : (fun z : I → ℝ => z + -u) ⁻¹' K ⊆ V := fun z hz => by
    simpa using hi (z + -u) hz
  refine le_trans ?_ (measureReal_mono (μ := shifted (0 : I → ℝ)) hh)
  rw [hm]
  linarith only [he]

end SomeBounds.Decoupling.Contraction
end
