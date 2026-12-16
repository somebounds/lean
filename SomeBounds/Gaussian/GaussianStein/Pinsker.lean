import Mathlib

/-! # Pinsker's inequality for probability measures -/

open MeasureTheory ProbabilityTheory InformationTheory Real Set

namespace GaussianStein

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Nonnegativity of the divergence to the exponential tilt of `Q`. -/
private theorem entropy_bound (hac : P ≪ Q) (hi : Integrable (llr P Q) P)
    {f : Ω → ℝ} (hp : Integrable f P) (hq : Integrable (fun x ↦ exp (f x)) Q) :
    (∫ x, f x ∂P) ≤ (klDiv P Q).toReal + log (∫ x, exp (f x) ∂Q) := by
  have := isProbabilityMeasure_tilted hq
  have ht := integral_llr_add_sub_measure_univ_nonneg
    (hac.trans (absolutelyContinuous_tilted hq)) (integrable_llr_tilted_right hac hp hi hq)
  rw [integral_llr_tilted_right hac hp hq hi, probReal_univ, probReal_univ] at ht
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  linarith

/-- Pinsker's inequality on any measurable event, for finite KL divergence.
The exponential tilt uses the centered event indicator and Hoeffding's lemma. -/
theorem pinsker (hac : P ≪ Q) (hi : Integrable (llr P Q) P)
    (B : Set Ω) (hB : MeasurableSet B) :
    |P.real B - Q.real B| ≤ √((1 / 2 : ℝ) * (klDiv P Q).toReal) := by
  let X : Ω → ℝ := B.indicator 1
  let t := 4 * (P.real B - Q.real B)
  have hm : Measurable X := measurable_const.indicator hB
  have hb : ∀ᵐ x ∂Q, X x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards with x
    by_cases hx : x ∈ B <;> simp [X, hx]
  have hs := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb
  have hx : Integrable X P := (integrable_const (1 : ℝ)).indicator hB
  have hp : Integrable (fun x ↦ t * (X x - ∫ y, X y ∂Q)) P :=
    (hx.sub (integrable_const _)).const_mul t
  have he := entropy_bound hac hi hp (hs.integrable_exp_mul t)
  have hl := Real.log_le_log (integral_exp_pos (hs.integrable_exp_mul t)) (hs.mgf_le t)
  rw [Real.log_exp] at hl
  rw [integral_const_mul, integral_sub hx (integrable_const _), integral_const,
    probReal_univ, one_smul] at he
  have h := he.trans (add_le_add_right hl _)
  simp only [X, integral_indicator_one hB] at h
  norm_num [t] at h
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith only [h]

end GaussianStein
