import SomeBounds.Decoupling.Products

/-! Restrict the exponential product estimate to paths that have already crossed a level. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace SomeBounds.Decoupling.Products
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {X A : ℕ → Ω → ℝ≥0∞} {B C : Set Ω}
  (h : Predict P ℱ X A)
include h

lemma restrict_budget (n : ℕ) (hB : MeasurableSet B)
    (hskip : ∀ ω ∉ B, ∀ i < n, X i ω = 1 ∧ A i ω = 1) :
    (∫⁻ ω in B, prefixProduct (ratios X A) n ω ∂P) ≤ P B := by
  have he : (∫⁻ ω in Bᶜ, prefixProduct (ratios X A) n ω ∂P) = P Bᶜ := by
    have ht : ∀ᵐ ω ∂P.restrict Bᶜ, prefixProduct (ratios X A) n ω = 1 := by
      filter_upwards [ae_restrict_mem hB.compl] with ω hw
      refine Finset.prod_eq_one fun i hi => ?_
      obtain ⟨hx,ha⟩ := hskip ω hw i (mem_range.mp hi)
      simp [ratios,normalize,correction,hx,ha]
    rw [lintegral_congr_ae ht,lintegral_const,Measure.restrict_apply_univ,one_mul]
  apply ENNReal.le_of_add_le_add_right (measure_ne_top P Bᶜ)
  rw [measure_add_measure_compl hB,measure_univ,← he,lintegral_add_compl _ hB]
  exact budget h n

theorem localized (n : ℕ) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hCB : C ⊆ B) (hskip : ∀ ω ∉ B, ∀ i < n, X i ω = 1 ∧ A i ω = 1)
    {u v : ℝ≥0∞} (hv : v ≠ ∞)
    (hx : ∀ ω ∈ C, u ≤ prefixProduct X n ω)
    (ha : ∀ ω ∈ C, prefixProduct A n ω ≤ v) :
    P C * u ≤ P B * v := by
  have hh : (∫⁻ _ in C, u ∂P) ≤ ∫⁻ ω in C, prefixProduct (ratios X A) n ω * v ∂P := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hC,ae_restrict_of_ae (ae_all_iff.mpr (zero h))]
      with ω hw hz
    refine (hx ω hw).trans (le_trans ?_ (mul_le_mul_right (ha ω hw) (prefixProduct (ratios X A) n ω)))
    unfold prefixProduct
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => recover (hz i)
  rw [setLIntegral_const,mul_comm u,lintegral_mul_const' _ _ hv] at hh
  exact hh.trans (mul_le_mul_left ((lintegral_mono_set hCB).trans
    (restrict_budget h n hB hskip)) _)

end SomeBounds.Decoupling.Products
end
