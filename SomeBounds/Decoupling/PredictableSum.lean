import SomeBounds.Decoupling.AdaptedPower

/-! A Rosenthal bound for nonnegative adapted terms, including order one. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace SomeBounds.Decoupling.Burkholder
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ} {q : ℝ} {n : ℕ}

/-- Sum the estimates with the same final power of the realized total. -/
lemma sum_advances (hq : 1 ≤ q) (hx : ∀ i ω, 0 ≤ X i ω)
    (hm : ∀ j, Measurable[ℱ (j+1)] (X j))
    (hl : ∀ j < n, MemLp (X j) (ENNReal.ofReal q) μ) :
    (∫ ω, total X n ω ^ q ∂μ) ≤ charge q *
    ((∫ ω, total X n ω ^ (q-1) * total (predicted μ ℱ X) n ω ∂μ) +
    ∑ i ∈ range n, (∫ ω, X i ω ^ q ∂μ)) := by
  let R (j : ℕ) := ∫ ω, total X j ω ^ q ∂μ
  let P (i : ℕ) (ω : Ω) := total X n ω ^ (q-1) * predicted μ ℱ X i ω
  have hP (i) (hi : i ∈ range n) : Integrable (P i) μ := by
    exact lp_product hq (total_nn hx n) (fun _ ↦ abs_nonneg _)
      ((total_meas hm n).mono (ℱ.le n) le_rfl) (predicted_meas μ ℱ X i)
      (total_lp hl le_rfl) (predicted_lp hq ℱ (hl i (mem_range.mp hi)))
  have a (i) (hi : i ∈ range n) : R (i+1) - R i ≤ charge q *
      ((∫ ω, P i ω ∂μ) + (∫ ω, X i ω ^ q ∂μ)) :=
    sub_le_iff_le_add'.mpr (adapted_advance hq hx hm hl (mem_range.mp hi))
  have h := Finset.sum_le_sum a
  have hz : R 0 = 0 := by simp [R,total,Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  rw [Finset.sum_range_sub,hz,sub_zero,← Finset.mul_sum,Finset.sum_add_distrib,
    ← integral_finsetSum _ hP] at h
  simpa only [R,P,total,Finset.mul_sum] using h

theorem adapted_sum (hq : 1 ≤ q) (hx : ∀ i ω, 0 ≤ X i ω)
    (hm : ∀ j, Measurable[ℱ (j+1)] (X j))
    (hl : ∀ j < n, MemLp (X j) (ENNReal.ofReal q) μ) :
    (∫ ω, total X n ω ^ q ∂μ) ≤
    (charge q)^q * (∫ ω, total (predicted μ ℱ X) n ω ^ q ∂μ) +
    q * charge q * ∑ i ∈ range n, (∫ ω, X i ω ^ q ∂μ) := by
  let Y := predicted μ ℱ X
  have hy (i) (ω) : 0 ≤ Y i ω := abs_nonneg _
  have a := total_lp hl le_rfl
  have b : MemLp (total Y n) (ENNReal.ofReal q) μ :=
    total_lp (fun i hi ↦ predicted_lp hq ℱ (hl i hi)) le_rfl
  have mY : Measurable (total Y n) := Finset.measurable_fun_sum _ fun i _ ↦
    predicted_meas μ ℱ X i
  have ix := lp_power hq (total_nn hx n) a
  have iy := lp_power hq (total_nn hy n) b
  have ih := lp_product hq (total_nn hx n) (total_nn hy n)
    ((total_meas hm n).mono (ℱ.le n) le_rfl) mY a b
  have he := integral_mono ((ih.const_mul (charge q)).const_mul q)
    ((ix.const_mul (q-1)).add (iy.const_mul ((charge q)^q)))
    fun ω ↦ absorb_power hq (total_nn hx n ω) (total_nn hy n ω)
  rw [integral_add' (ix.const_mul _) (iy.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  have ht := sum_advances hq hx hm hl
  unfold Y at he
  have hq' := zero_le_one.trans hq
  linear_combination q * ht + he

end SomeBounds.Decoupling.Burkholder
end
