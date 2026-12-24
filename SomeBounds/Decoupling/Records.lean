import SomeBounds.Concentration.MartingaleConcentration
import SomeBounds.Decoupling.PowerGap
import SomeBounds.Decoupling.Subordination

/-! Doob's bound from one supporting line at the current record. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset MartingaleConcentration
open scoped ENNReal

namespace SomeBounds.Decoupling.Burkholder

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m}
  [NormedAddCommGroup E] {M : ℕ → Ω → E} {p : ℝ} {n i : ℕ}

lemma last_le (M : ℕ → Ω → E) (i : ℕ) (ω : Ω) :
    ‖M i ω‖ ≤ maxNorm M i ω :=
  le_sup' (f := fun j ↦ ‖M j ω‖) (mem_range.mpr i.lt_succ_self)

lemma max_pos (M : ℕ → Ω → E) (i : ℕ) (ω : Ω) : 0 ≤ maxNorm M i ω :=
  (norm_nonneg _).trans (last_le M i ω)

lemma max_step (M : ℕ → Ω → E) (i : ℕ) (ω : Ω) :
    maxNorm M (i+1) ω = max (maxNorm M i ω) ‖M (i+1) ω‖ := by
  unfold maxNorm
  simp only [range_add_one (n := i+1), sup'_insert nonempty_range_add_one]
  exact max_comm _ _

lemma max_start (M : ℕ → Ω → E) :
    maxNorm M 0 = fun ω ↦ ‖M 0 ω‖ := by ext; simp [maxNorm]

variable [NormedSpace ℝ E]

lemma records_meas (hM : Martingale M ℱ μ) (i : ℕ) :
    Measurable[ℱ i] (maxNorm M i) := by
  induction i with
  | zero =>
    rw [max_start]
    exact (hM.stronglyMeasurable _).norm.measurable
  | succ i ih =>
    rw [show maxNorm M (i+1) = fun ω ↦ max (maxNorm M i ω) ‖M (i+1) ω‖ from
      funext (max_step M i)]
    exact (ih.mono (ℱ.mono i.le_succ) le_rfl).max (hM.stronglyMeasurable _).norm.measurable

variable [CompleteSpace E]

lemma lp_past (hp : 1 < p) (hM : Martingale M ℱ μ) (hL : MemLp (M n) (ENNReal.ofReal p) μ)
    (hi : i ≤ n) : MemLp (M i) (ENNReal.ofReal p) μ :=
  (hL.condExp (m := ℱ i) (by simpa using ENNReal.ofReal_le_ofReal hp.le)).ae_eq
    (hM.condExp_ae_eq hi)

lemma records_lp (hp : 1 < p) (hM : Martingale M ℱ μ) (hL : MemLp (M n) (ENNReal.ofReal p) μ)
    (hi : i ≤ n) : MemLp (maxNorm M i) (ENNReal.ofReal p) μ := by
  induction i with
  | zero =>
    rw [max_start]
    exact (lp_past hp hM hL hi).norm
  | succ i ih =>
    rw [show maxNorm M (i+1) = fun ω ↦ max (maxNorm M i ω) ‖M (i+1) ω‖ from
      funext (max_step M i)]
    exact (ih (Nat.le_of_succ_le hi)).sup (lp_past hp hM hL hi).norm

variable [IsFiniteMeasure μ]

lemma record_power (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) (hi : i ≤ n) :
    Integrable (fun ω ↦ maxNorm M i ω ^ p) μ := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (max_pos M i _)] using
    real_power hp (records_lp hp hM hL hi)

lemma record_product (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) {j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Integrable (fun ω ↦ maxNorm M i ω ^ (p-1) * ‖M j ω‖) μ :=
  product_integrable hp (max_pos M i) (fun _ ↦ norm_nonneg _)
    ((records_meas hM i).mono (ℱ.le i) le_rfl)
    ((hM.stronglyMeasurable j).mono (ℱ.le j)).norm.measurable
    (record_power hp hM hL hi) (real_power hp (lp_past hp hM hL hj))

lemma record_cost (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) {j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Integrable (fun ω ↦ gap p (maxNorm M i ω) ‖M j ω‖) μ := by
  simp only [gap,mul_assoc]
  exact ((record_power hp hM hL hi).const_mul _).sub
    ((record_product hp hM hL hi hj).const_mul _)

lemma record_mean (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) (hi : i ≤ n) :
    (∫ ω, gap p (maxNorm M i ω) ‖M i ω‖ ∂μ) ≤ 0 := by
  induction i with
  | zero =>
    rw [max_start]
    exact integral_nonpos fun ω ↦ by rw [gap_self hp (norm_nonneg _)]; exact neg_nonpos.mpr (by positivity)
  | succ i ih =>
    have ht := Nat.le_of_succ_le hi
    let w (ω : Ω) := maxNorm M i ω ^ (p-1)
    let X (j : ℕ) (ω : Ω) := ‖M j ω‖
    have hm : StronglyMeasurable[ℱ i] w :=
      ((records_meas hM i).pow_const (p-1)).stronglyMeasurable
    have a : Integrable (w * X i) μ := record_product hp hM hL ht ht
    have b : Integrable (w * X (i+1)) μ := record_product hp hM hL ht hi
    have hl : (∫ ω, w ω * X i ω ∂μ) ≤ ∫ ω, w ω * X (i+1) ω ∂μ := by
      have hS : Submartingale X ℱ μ := norm_submartingale hM
      change (∫ ω, (w * X i) ω ∂μ) ≤ ∫ ω, (w * X (i+1)) ω ∂μ
      rw [← integral_condExp (ℱ.le i) (f := w * X (i+1))]
      apply integral_mono_ae a integrable_condExp
      filter_upwards [hS.ae_le_condExp i.le_succ,
        condExp_mul_of_stronglyMeasurable_left hm b (hS.integrable (i+1))] with ω he hf
      rw [hf,Pi.mul_apply,Pi.mul_apply]
      exact mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (max_pos M i ω) _)
    have h₀ := record_cost hp hM hL hi hi
    have h₁ := record_cost hp hM hL ht hi
    refine (integral_mono h₀ h₁ fun ω ↦ ?_).trans ?_
    · rw [max_step]
      exact gap_update hp (max_pos _ _ _) (norm_nonneg _)
    · have g (j) (hj : j ≤ n) :
          (∫ ω, gap p (maxNorm M i ω) ‖M j ω‖ ∂μ) =
          (p-1) * (∫ ω, maxNorm M i ω ^ p ∂μ) - p * (∫ ω, w ω * X j ω ∂μ) := by
        simp only [gap,mul_assoc,w,X]
        rw [integral_sub ((record_power hp hM hL ht).const_mul _)
          ((record_product hp hM hL ht hj).const_mul _),integral_const_mul,integral_const_mul]
      rw [g _ hi]
      specialize ih ht
      rw [g _ ht] at ih
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ p)) _).trans ih

theorem doob_moment (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, maxNorm M n ω ^ p ∂μ) ≤ (p/(p-1))^p * (∫ ω, ‖M n ω‖ ^ p ∂μ) := by
  have hc := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have a := (real_power hp hL).const_mul ((p/(p-1))^p)
  have b := (record_cost hp hM hL le_rfl le_rfl).const_mul (p/(p-1))
  have h := integral_mono (record_power hp hM hL le_rfl) (a.add b)
    fun ω ↦ gap_end hp (max_pos M n ω) (norm_nonneg (M n ω))
  rw [integral_add' a b,integral_const_mul,integral_const_mul] at h
  exact h.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hc.le (record_mean hp hM hL le_rfl)))

theorem doob_lp (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    lpNorm (maxNorm M n) (ENNReal.ofReal p) μ ≤
      p/(p-1) * lpNorm (M n) (ENNReal.ofReal p) μ := by
  refine root_bound (zero_lt_one.trans hp)
    (div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)).le hL.aestronglyMeasurable
    (records_lp hp hM hL le_rfl).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs,abs_of_nonneg (max_pos M n _)] using doob_moment hp hM hL

end SomeBounds.Decoupling.Burkholder
end
