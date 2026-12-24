import SomeBounds.Decoupling.PowerIncrement

/-! Compare nonnegative adapted sums with the sums of their predictions. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal

namespace SomeBounds.Decoupling.Burkholder
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ} {q : ℝ} {i n : ℕ}

def total (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) := ∑ j ∈ range i, X j ω

/-- Use the nonnegative version of the conditional mean. -/
def predicted (μ : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :=
  |μ[X i | ℱ i] ω|

lemma total_nn (hx : ∀ i ω, 0 ≤ X i ω) (i : ℕ) (ω : Ω) : 0 ≤ total X i ω :=
  sum_nonneg (fun j _ ↦ hx j ω)

lemma total_le (hx : ∀ i ω, 0 ≤ X i ω) (hi : i ≤ n) (ω : Ω) :
    total X i ω ≤ total X n ω :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun j _ _ ↦ hx j ω)

lemma total_meas (hm : ∀ j, Measurable[ℱ (j+1)] (X j)) (i : ℕ) :
    Measurable[ℱ i] (total X i) :=
  Finset.measurable_fun_sum _ (fun j hj ↦ (hm j).mono (ℱ.mono (mem_range.mp hj)) le_rfl)

omit [IsFiniteMeasure μ] in
lemma total_lp (hl : ∀ j < n, MemLp (X j) (ENNReal.ofReal q) μ) (hi : i ≤ n) :
    MemLp (total X i) (ENNReal.ofReal q) μ :=
  memLp_finsetSum (range i) fun j hj ↦ hl j ((mem_range.mp hj).trans_le hi)

lemma predicted_meas (μ : Measure Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (i : ℕ) :
    Measurable (predicted μ ℱ X i) :=
  ((stronglyMeasurable_condExp (m := ℱ i) (μ := μ) (f := X i)).mono (ℱ.le i)).measurable.abs

omit [IsFiniteMeasure μ] in
lemma predicted_lp (hq : 1 ≤ q) (ℱ : Filtration ℕ m) (hl : MemLp (X i) (ENNReal.ofReal q) μ) :
    MemLp (predicted μ ℱ X i) (ENNReal.ofReal q) μ := by
  have hp : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  exact (hl.condExp (m := ℱ i) hp).norm

omit [IsFiniteMeasure μ] in
lemma prediction_eq (ℱ : Filtration ℕ m) (μ : Measure Ω) (hx : ∀ i ω, 0 ≤ X i ω) (i : ℕ) :
    predicted μ ℱ X i =ᵐ[μ] μ[X i | ℱ i] := by
  have he : 0 ≤ᵐ[μ] X i := ae_of_all _ (hx i)
  filter_upwards [condExp_nonneg (m := ℱ i) he] with ω h
  exact abs_of_nonneg h

lemma replace_next (hq : 1 ≤ q) (hx : ∀ i ω, 0 ≤ X i ω)
    (hm : ∀ j, Measurable[ℱ (j+1)] (X j))
    (hl : ∀ j < n, MemLp (X j) (ENNReal.ofReal q) μ) (hi : i < n) :
    (∫ ω, total X i ω ^ (q-1) * X i ω ∂μ) ≤
      ∫ ω, total X n ω ^ (q-1) * predicted μ ℱ X i ω ∂μ := by
  let W (ω : Ω) := total X i ω ^ (q-1)
  have hw : StronglyMeasurable[ℱ i] W :=
    ((total_meas hm i).pow_const _).stronglyMeasurable
  have mx (j) := (total_meas hm j).mono (ℱ.le j) le_rfl
  have hiX : Integrable (X i) μ :=
    (hl i hi).integrable (by simpa using ENNReal.ofReal_le_ofReal hq)
  have hp := predicted_lp hq ℱ (hl i hi)
  have hiW : Integrable (W * X i) μ := lp_product hq (total_nn hx i) (hx i) (mx i)
    ((hm i).mono (ℱ.le _) le_rfl) (total_lp hl hi.le) (hl i hi)
  have hiN := lp_product hq (total_nn hx n) (fun ω ↦ abs_nonneg (μ[X i | ℱ i] ω))
    (mx n) (predicted_meas μ ℱ X i) (total_lp hl le_rfl) hp
  change (∫ ω, (W * X i) ω ∂μ) ≤ _
  rw [← integral_condExp (ℱ.le i)]
  refine integral_mono_ae integrable_condExp hiN ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hw hiW hiX,
    prediction_eq ℱ μ hx i] with ω h e
  rw [h,Pi.mul_apply,← e]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (total_nn hx i ω) (total_le hx hi.le ω) (sub_nonneg.mpr hq))
    (abs_nonneg _)

lemma adapted_advance (hq : 1 ≤ q) (hx : ∀ i ω, 0 ≤ X i ω)
    (hm : ∀ j, Measurable[ℱ (j+1)] (X j))
    (hl : ∀ j < n, MemLp (X j) (ENNReal.ofReal q) μ) (hi : i < n) :
    (∫ ω, total X (i+1) ω ^ q ∂μ) ≤ (∫ ω, total X i ω ^ q ∂μ) +
    charge q * ((∫ ω, total X n ω ^ (q-1) * predicted μ ℱ X i ω ∂μ) +
      (∫ ω, X i ω ^ q ∂μ)) := by
  have a := lp_power hq (total_nn hx (i+1)) (total_lp hl hi)
  have b := lp_power hq (total_nn hx i) (total_lp hl hi.le)
  have c := lp_product hq (total_nn hx i) (hx i) ((total_meas hm i).mono (ℱ.le i) le_rfl)
    ((hm i).mono (ℱ.le _) le_rfl) (total_lp hl hi.le) (hl i hi)
  have d := lp_power hq (hx i) (hl i hi)
  have w := (c.add d).const_mul (charge q)
  have h := integral_mono a (b.add w) fun ω ↦ by
    simpa only [Pi.add_apply,total,sum_range_succ] using added hq (total_nn hx i ω) (hx i ω)
  rw [integral_add' b w,integral_const_mul,integral_add' c d] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (replace_next hq hx hm hl hi) le_rfl) (charge_pos hq).le))

end SomeBounds.Decoupling.Burkholder
end
