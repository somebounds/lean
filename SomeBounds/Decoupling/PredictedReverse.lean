import SomeBounds.Decoupling.PredictableSum

/-! Reverse bounds for the predictions and the individual powers. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace SomeBounds.Decoupling.Burkholder
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ} {q : ℝ} {n i : ℕ}

lemma prediction_past (μ : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (i : ℕ) :
    Measurable[ℱ i] (total (predicted μ ℱ X) (i+1)) := by
  refine Finset.measurable_fun_sum _ fun j hj ↦ ?_
  have he : StronglyMeasurable[ℱ j] (μ[X j | ℱ j]) := stronglyMeasurable_condExp
  exact (he.norm.mono (ℱ.mono (Nat.le_of_lt_succ (mem_range.mp hj)))).measurable

lemma reverse_step (hq : 1 ≤ q) (hx : ∀ i ω, 0 ≤ X i ω)
    (hm : ∀ j, Measurable[ℱ (j+1)] (X j))
    (hl : ∀ j < n, MemLp (X j) (ENNReal.ofReal q) μ) (hi : i < n) :
    let Y := predicted μ ℱ X
    (∫ ω, total Y (i+1) ω ^ q ∂μ) - (∫ ω, total Y i ω ^ q ∂μ) ≤
    q * ∫ ω, total Y n ω ^ (q-1) * X i ω ∂μ := by
  let Y := predicted μ ℱ X
  let W (ω) := total Y (i+1) ω ^ (q-1)
  have hy (j ω) : 0 ≤ Y j ω := abs_nonneg _
  have yl (j) (hj : j < n) : MemLp (Y j) (ENNReal.ofReal q) μ := predicted_lp hq ℱ (hl j hj)
  have ym (j) : Measurable (total Y j) :=
    Finset.measurable_fun_sum _ fun k _ ↦ predicted_meas μ ℱ X k
  have xi := (hl i hi).integrable (by simpa using ENNReal.ofReal_le_ofReal hq)
  have xm := (hm i).mono (ℱ.le _) le_rfl
  have wi : Integrable (W * X i) μ :=
    lp_product hq (total_nn hy _) (hx i) (ym _) xm (total_lp yl hi) (hl i hi)
  have wj : Integrable (W * Y i) μ :=
    lp_product hq (total_nn hy _) (hy i) (ym _) (predicted_meas μ ℱ X i)
      (total_lp yl hi) (yl i hi)
  have wk := lp_product hq (total_nn hy n) (hx i) (ym n) xm (total_lp yl le_rfl) (hl i hi)
  have wm : StronglyMeasurable[ℱ i] W :=
    ((prediction_past μ ℱ X i).pow_const _).stronglyMeasurable
  have eq : (∫ ω, (W * Y i) ω ∂μ) = (∫ ω, (W * X i) ω ∂μ) := by
    rw [← integral_condExp (ℱ.le i) (f := W * X i)]
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left wm wi xi,
      prediction_eq ℱ μ hx i] with ω h e
    simp only [h,Pi.mul_apply,Y,e]
  have hle := integral_mono wi wk (fun ω ↦
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (total_nn hy _ ω)
      (total_le hy hi ω) (sub_nonneg.mpr hq)) (hx i ω))
  have a := lp_power hq (total_nn hy (i+1)) (total_lp yl hi)
  have b := lp_power hq (total_nn hy i) (total_lp yl hi.le)
  have h := integral_mono a (b.add (wj.const_mul q)) fun ω ↦ by
    simpa only [W,Pi.add_apply,Pi.mul_apply,total,sum_range_succ] using
      advance hq (total_nn hy i ω) (hy i ω)
  rw [integral_add' b (wj.const_mul _),integral_const_mul,eq] at h
  exact (sub_le_iff_le_add'.mpr h).trans
    (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hq))

theorem predicted_reverse (hq : 1 ≤ q) (hx : ∀ i ω, 0 ≤ X i ω)
    (hm : ∀ j, Measurable[ℱ (j+1)] (X j))
    (hl : ∀ j < n, MemLp (X j) (ENNReal.ofReal q) μ) :
    (∫ ω, total (predicted μ ℱ X) n ω ^ q ∂μ) ≤ q^q * (∫ ω, total X n ω ^ q ∂μ) := by
  let Y := predicted μ ℱ X
  let V := total Y n
  let R (i) := ∫ ω, total Y i ω ^ q ∂μ
  let U (i : ℕ) (ω : Ω) := V ω ^ (q-1) * X i ω
  have hq' := zero_le_one.trans hq
  have hv : ∀ ω, 0 ≤ V ω := total_nn (X := Y) (fun _ _ ↦ abs_nonneg _) n
  have mv : Measurable V := Finset.measurable_fun_sum _ fun j _ ↦ predicted_meas μ ℱ X j
  have lv : MemLp V (ENNReal.ofReal q) μ :=
    total_lp (fun j hj ↦ predicted_lp hq ℱ (hl j hj)) le_rfl
  have hi (i) (h : i ∈ range n) : Integrable (U i) μ :=
    lp_product hq hv (hx i) mv ((hm i).mono (ℱ.le _) le_rfl) lv (hl i (mem_range.mp h))
  have step (i) (h : i ∈ range n) :
      R (i+1) - R i ≤ q * ∫ ω, U i ω ∂μ :=
    reverse_step hq hx hm hl (mem_range.mp h)
  have h := Finset.sum_le_sum step
  have hz : R 0 = 0 := by simp [R,total,Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  rw [Finset.sum_range_sub,hz,sub_zero,← Finset.mul_sum,← integral_finsetSum _ hi] at h
  have ht : (∫ ω, V ω ^ q ∂μ) ≤ q * ∫ ω, V ω ^ (q-1) * total X n ω ∂μ := by
    simpa only [R,V,U,total,Finset.mul_sum] using h
  have iv := lp_power hq hv lv
  have lx := total_lp hl le_rfl
  have hx' := total_nn hx n
  have ix := lp_power hq hx' lx
  have im := lp_product hq hv hx' mv ((total_meas hm n).mono (ℱ.le _) le_rfl) lv lx
  have he := integral_mono ((im.const_mul q).const_mul q)
    ((iv.const_mul (q-1)).add (ix.const_mul (q^q))) fun ω ↦ by
      have h' := power_one hq (hv ω) (mul_nonneg hq' (hx' ω))
      rw [Real.mul_rpow hq' (hx' ω)] at h'
      exact le_trans (le_of_eq (by ring)) h'
  rw [integral_add' (iv.const_mul _) (ix.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  change (∫ ω, V ω ^ q ∂μ) ≤ _
  linear_combination q * ht + he

lemma individual_power (hq : 1 ≤ q) (hx : ∀ i ω, 0 ≤ X i ω)
    (hl : ∀ j < n, MemLp (X j) (ENNReal.ofReal q) μ) :
    (∑ i ∈ range n, ∫ ω, X i ω ^ q ∂μ) ≤ ∫ ω, total X n ω ^ q ∂μ := by
  have hi (i) (h : i ∈ range n) := lp_power hq (hx i) (hl i (mem_range.mp h))
  rw [← integral_finsetSum _ hi]
  refine integral_mono (integrable_finsetSum _ hi)
    (lp_power hq (total_nn hx n) (total_lp hl le_rfl)) fun ω ↦ ?_
  suffices ∀ j, (∑ i ∈ range j, X i ω ^ q) ≤ total X j ω ^ q from this n
  intro j
  induction j with
  | zero => simp [total,Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  | succ j ih =>
    rw [sum_range_succ,show total X (j+1) ω = total X j ω + X j ω by simp [total,sum_range_succ]]
    exact (add_le_add ih le_rfl).trans (Real.add_rpow_le_rpow_add (total_nn hx j ω) (hx j ω) hq)

end SomeBounds.Decoupling.Burkholder
end
