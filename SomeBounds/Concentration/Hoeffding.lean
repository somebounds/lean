import Mathlib

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Hoeffding

/-- The two-sided Hoeffding bound under the product of the row laws. -/
theorem hoeffdingAll {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] (Y : Fin n → Ω → ℝ) (l u : Fin n → ℝ) :
    (∀ i, Measurable (Y i)) →
    (∀ i, ∫ x, Y i x ∂P i = 0) →
    (∀ i, ∀ᵐ x ∂P i, Y i x ∈ Set.Icc (l i) (u i)) →
    0 < (∑ i, (u i - l i)^2) → ∀ t > (0 : ℝ),
    (Measure.pi P).real {w | t < |∑ i, Y i (w i)|} ≤
      2*Real.exp (-2*t^2 / (∑ i, (u i - l i)^2)) := by
  intro hmeas hmean hbounded hwidth t ht
  let c (i : Fin n) := (‖u i - l i‖₊ / 2) ^ 2
  let S (w : Fin n → Ω) := ∑ i, Y i (w i)
  have hsum : HasSubgaussianMGF S (∑ i, c i) (Measure.pi P) := by
    apply HasSubgaussianMGF.sum_of_iIndepFun (s := univ)
      (iIndepFun_pi (X := Y) fun i => (hmeas i).aemeasurable)
    intro i _
    apply HasSubgaussianMGF.of_map (measurePreserving_eval P i).aemeasurable
    rw [(measurePreserving_eval P i).map_eq]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hmeas i).aemeasurable (hbounded i) (hmean i)
  have hscale : ((∑ i, c i : ℝ≥0) : ℝ) = (∑ i, (u i - l i)^2) / 4 := by
    rw [NNReal.coe_sum, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    norm_num [c, div_pow, Real.norm_eq_abs, sq_abs]
  have hexponent : -t^2 / (2 * ((∑ i, c i : ℝ≥0) : ℝ)) =
      -2*t^2 / (∑ i, (u i - l i)^2) := by
    rw [hscale]
    field_simp [ne_of_gt hwidth]
    ring
  have hincl : {w | t < |S w|} ⊆ {w | t ≤ S w} ∪ {w | t ≤ (-S) w} := by
    intro w hw
    change t < |S w| at hw
    change t ≤ S w ∨ t ≤ -(S w)
    rw [abs_eq_max_neg, lt_max_iff] at hw
    exact hw.imp le_of_lt le_of_lt
  have htail := add_le_add (hsum.measure_ge_le ht.le) (hsum.neg.measure_ge_le ht.le)
  rw [hexponent, ← two_mul] at htail
  exact (measureReal_mono hincl).trans ((measureReal_union_le _ _).trans htail)

end Hoeffding
