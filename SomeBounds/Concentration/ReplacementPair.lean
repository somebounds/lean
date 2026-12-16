import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpOrder

open MeasureTheory ProbabilityTheory

namespace PositiveReplacement

/-- For two independent copies, exchangeability assigns half the mean squared
difference to its positive part. Their difference has twice the variance. -/
theorem variance_eq_positive_pair {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ) (hf : MemLp f 2 μ) :
    variance f μ = ∫ p : Z × Z, (max (f p.1 - f p.2) 0)^2 ∂μ.prod μ := by
  let D := fun p : Z × Z => f p.1 - f p.2
  let K := fun p : Z × Z => (max (D p) 0)^2
  have old := hf.comp_fst μ
  have fresh := hf.comp_snd μ
  have hD : MemLp D 2 (μ.prod μ) := old.sub fresh
  have hK : Integrable K (μ.prod μ) := (hD.sup (memLp_const (0 : ℝ))).integrable_sq
  have hzero : ∫ p, D p ∂μ.prod μ = 0 := by
    dsimp [D]
    rw [integral_sub (old.integrable one_le_two) (fresh.integrable one_le_two),
      integral_fun_fst, integral_fun_snd]
    simp
  have hvar : variance D (μ.prod μ) = variance f μ + variance f μ := by
    simpa only [D, sub_eq_add_neg, Pi.neg_apply, variance_neg] using variance_add_prod hf hf.neg
  rw [variance_eq_integral hD.aemeasurable, hzero] at hvar
  simp only [sub_zero] at hvar
  have hsplit : (fun p => (D p)^2) = fun p => K p + K p.swap := by
    funext p
    dsimp [K,D]
    rcases le_total (f p.1) (f p.2) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have hswap : Integrable (fun p : Z × Z => K p.swap) (μ.prod μ) := hK.swap
  rw [hsplit, integral_add hK hswap, integral_prod_swap K] at hvar
  change variance f μ = ∫ p, K p ∂μ.prod μ
  linarith

end PositiveReplacement
