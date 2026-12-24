/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.Inference.InferenceSlutsky
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic

/-! # Weak laws for independent rows and variance-estimator consistency

Rows live on varying probability spaces `(Ωr n, P n)`; within a row the
summands are independent and need not be identically distributed.

* `vanishes_of_variance_sum` (Chebyshev weak law): if the variances of the
  summands add to `o(1)`, the centered row sum vanishes in probability.
* `vanishes_of_truncation` (truncation weak law): for weights `aₙⱼ ≥ 0` with
  bounded total and vanishing maximum, and summands with a common
  first-moment tail bound `E[|Y|; |Y| > M] ≤ τ(M) → 0`, the weighted centered
  sum `∑ⱼ aₙⱼ (Yₙⱼ - E Yₙⱼ)` vanishes in probability. Applied to squared
  influence values with `aₙⱼ = 1/n` this is consistency of the empirical
  second moment.
* `sum_sq_replace` and `vanishes_replace`: replacing influence values `L` by
  estimates `L̂` changes a weighted second moment by at most
  `2 (∑ w L²)^{1/2} (∑ w (L̂ - L)²)^{1/2} + ∑ w (L̂ - L)²`.
* `vanishes_sqrt_ratio`: `V̂ → c > 0` in probability gives `√V̂ / √c → 1`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace InferenceToolkit

variable {Ωr : ℕ → Type*} [∀ n, MeasurableSpace (Ωr n)]
  {P : (n : ℕ) → Measure (Ωr n)} [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ}

/-- **Chebyshev weak law for independent rows.** -/
theorem vanishes_of_variance_sum {Z : (n : ℕ) → Fin (k n) → Ωr n → ℝ}
    (hind : ∀ n, iIndepFun (Z n) (P n)) (hL2 : ∀ n j, MemLp (Z n j) 2 (P n))
    (hvar : Tendsto (fun n ↦ ∑ j, variance (Z n j) (P n)) atTop (𝓝 0)) :
    VanishesInProbability P atTop (fun n ω ↦ ∑ j, (Z n j ω - ∫ x, Z n j x ∂P n)) := by
  intro ε hε
  have hlim : Tendsto (fun n ↦ (∑ j, variance (Z n j) (P n)) / ε ^ 2) atTop (𝓝 0) := by
    simpa using hvar.div_const (ε ^ 2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim
  set S : Ωr n → ℝ := ∑ j, Z n j with hSdef
  have hSapp : ∀ ω, S ω = ∑ j, Z n j ω := fun ω ↦ by simp [S, Finset.sum_apply]
  have hS : MemLp S 2 (P n) := memLp_finsetSum' _ fun j _ ↦ hL2 n j
  have hmeanS : ∫ ω, S ω ∂P n = ∑ j, ∫ ω, Z n j ω ∂P n := by
    simp_rw [hSapp]
    exact integral_finsetSum _ fun j _ ↦ (hL2 n j).integrable one_le_two
  have hvarS : variance S (P n) = ∑ j, variance (Z n j) (P n) :=
    IndepFun.variance_sum (fun j _ ↦ hL2 n j) (fun i _ j _ hij ↦ (hind n).indepFun hij)
  have hcheb := meas_ge_le_variance_div_sq hS hε
  have hset : {ω | ε ≤ ‖∑ j, (Z n j ω - ∫ x, Z n j x ∂P n)‖} = {ω | ε ≤ |S ω - (P n)[S]|} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, Real.norm_eq_abs, hmeanS, hSapp, Finset.sum_sub_distrib]
  rw [hset, measureReal_def]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), hvarS] at h

/-- Truncation at level `M`. -/
def trunc (M x : ℝ) : ℝ := {y : ℝ | |y| ≤ M}.indicator id x

theorem measurable_trunc (M : ℝ) : Measurable (trunc M) :=
  measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)

theorem abs_trunc_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |trunc M x| ≤ M := by
  unfold trunc
  by_cases hx : |x| ≤ M
  · rw [indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ M} from hx)]; exact hx
  · rw [indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ M} from hx)]; simpa using hM

/-- The part above the truncation level: `|x - trunc M x| = |x| 1{|x| > M}`. -/
theorem abs_sub_trunc (M x : ℝ) :
    |x - trunc M x| = {y : ℝ | M < |y|}.indicator (fun y ↦ |y|) x := by
  unfold trunc
  by_cases hx : |x| ≤ M
  · rw [indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ M} from hx),
      indicator_of_notMem (show x ∉ {y : ℝ | M < |y|} from not_lt.mpr hx)]
    simp
  · rw [indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ M} from hx),
      indicator_of_mem (show x ∈ {y : ℝ | M < |y|} from lt_of_not_ge hx)]
    simp

/-- **Truncation weak law for weighted independent rows.** -/
theorem vanishes_of_truncation {Y : (n : ℕ) → Fin (k n) → Ωr n → ℝ}
    {a : (n : ℕ) → Fin (k n) → ℝ}
    (hind : ∀ n, iIndepFun (Y n) (P n)) (hYm : ∀ n j, Measurable (Y n j))
    (hY1 : ∀ n j, Integrable (Y n j) (P n))
    {τ : ℝ → ℝ} (hτ : ∀ n j M, ∫ ω in {ω | M < |Y n j ω|}, |Y n j ω| ∂P n ≤ τ M)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (ha : ∀ n j, 0 ≤ a n j) {B : ℝ} (hB : ∀ᶠ n in atTop, ∑ j, a n j ≤ B)
    (hmax : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, a n j ≤ δ) :
    VanishesInProbability P atTop
      (fun n ω ↦ ∑ j, a n j * (Y n j ω - ∫ x, Y n j x ∂P n)) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  set B' := max B 1 with hB'
  have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- choose the truncation level
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hτ0) (η * ε / (8 * B')) (by positivity))
  set M := max M₀ 1 with hMdef
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hτM : τ M < η * ε / (8 * B') := by
    have := hM₀ M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  -- the truncated part
  let Z : (n : ℕ) → Fin (k n) → Ωr n → ℝ := fun n j ω ↦ a n j * trunc M (Y n j ω)
  have hZm : ∀ n j, Measurable (Z n j) := fun n j ↦
    ((measurable_trunc M).comp (hYm n j)).const_mul _
  have hZb : ∀ n j ω, |Z n j ω| ≤ a n j * M := fun n j ω ↦ by
    simp only [Z, abs_mul, abs_of_nonneg (ha n j)]
    exact mul_le_mul_of_nonneg_left (abs_trunc_le hM0 _) (ha n j)
  have hZ2 : ∀ n j, MemLp (Z n j) 2 (P n) := fun n j ↦
    MemLp.of_bound (hZm n j).aestronglyMeasurable (a n j * M)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hZb n j ω)
  have hZind : ∀ n, iIndepFun (Z n) (P n) := fun n ↦
    (hind n).comp (fun j x ↦ a n j * trunc M x) fun j ↦ (measurable_trunc M).const_mul _
  have hZvar : Tendsto (fun n ↦ ∑ j, variance (Z n j) (P n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro θ hθ
    filter_upwards [hB, hmax (θ / (2 * B' * (M ^ 2 + 1))) (by positivity)] with n hBn hmn
    have hv : ∀ j, variance (Z n j) (P n) ≤ (a n j * M) ^ 2 := fun j ↦ by
      refine (variance_le_expectation_sq (hZm n j).aestronglyMeasurable).trans ?_
      calc ∫ ω, (Z n j ^ 2) ω ∂P n ≤ ∫ _ω, (a n j * M) ^ 2 ∂P n := by
            refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
              (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
            simp only [Pi.pow_apply]
            exact sq_le_sq' (abs_le.mp (hZb n j ω)).1 (abs_le.mp (hZb n j ω)).2
        _ = (a n j * M) ^ 2 := by simp
    have hsum : ∑ j, variance (Z n j) (P n) ≤ θ / 2 := by
      calc ∑ j, variance (Z n j) (P n) ≤ ∑ j, (a n j * M) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hv j
        _ ≤ ∑ j, a n j * ((θ / (2 * B' * (M ^ 2 + 1))) * M ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [mul_pow, sq (a n j), mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hmn j) (sq_nonneg _)) (ha n j)
        _ = (∑ j, a n j) * ((θ / (2 * B' * (M ^ 2 + 1))) * M ^ 2) := by rw [Finset.sum_mul]
        _ ≤ B' * ((θ / (2 * B' * (M ^ 2 + 1))) * M ^ 2) :=
            mul_le_mul_of_nonneg_right (hBn.trans (le_max_left _ _)) (by positivity)
        _ ≤ θ / 2 := by
            rw [show B' * ((θ / (2 * B' * (M ^ 2 + 1))) * M ^ 2) =
              (θ / 2) * (M ^ 2 / (M ^ 2 + 1)) by field_simp]
            have : M ^ 2 / (M ^ 2 + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _)]
    linarith
  have hZvan := vanishes_of_variance_sum hZind hZ2 hZvar (ε / 2) (by positivity)
  -- the tail part, by Markov
  let c : (n : ℕ) → Fin (k n) → ℝ := fun n j ↦ ∫ ω in {ω | M < |Y n j ω|}, |Y n j ω| ∂P n
  let F : (n : ℕ) → Ωr n → ℝ := fun n ω ↦
    ∑ j, a n j * ({y : ℝ | M < |y|}.indicator (fun y ↦ |y|) (Y n j ω) + c n j)
  have hind_meas : ∀ n j, MeasurableSet {ω | M < |Y n j ω|} := fun n j ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hYm n j))
  have hcn : ∀ n j, 0 ≤ c n j := fun n j ↦
    setIntegral_nonneg (hind_meas n j) fun ω _ ↦ abs_nonneg _
  have hF0 : ∀ n ω, 0 ≤ F n ω := fun n ω ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (ha n j) (add_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _) (hcn n j))
  have hindF : ∀ n j, ∫ ω, {y : ℝ | M < |y|}.indicator (fun y ↦ |y|) (Y n j ω) ∂P n = c n j :=
    fun n j ↦ by
      show _ = ∫ ω in {ω | M < |Y n j ω|}, |Y n j ω| ∂P n
      rw [← integral_indicator (hind_meas n j)]
      rfl
  have hindI : ∀ n j, Integrable (fun ω ↦ {y : ℝ | M < |y|}.indicator (fun y ↦ |y|) (Y n j ω))
      (P n) := fun n j ↦ by
    have : (fun ω ↦ {y : ℝ | M < |y|}.indicator (fun y ↦ |y|) (Y n j ω)) =
        {ω | M < |Y n j ω|}.indicator (fun ω ↦ |Y n j ω|) := rfl
    rw [this]
    exact (hY1 n j).abs.indicator (hind_meas n j)
  have hFint : ∀ n, Integrable (F n) (P n) := fun n ↦
    integrable_finsetSum _ fun j _ ↦ ((hindI n j).add (integrable_const _)).const_mul _
  set t := max (τ M) 0 with htdef
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht : t < η * ε / (8 * B') := max_lt hτM (by positivity)
  have hct : ∀ n j, c n j ≤ t := fun n j ↦ (hτ n j M).trans (le_max_left _ _)
  have hFmean : ∀ n, ∑ j, a n j ≤ B → ∫ ω, F n ω ∂P n ≤ 2 * B' * t := fun n hBn ↦ by
    simp only [F]
    have hIj : ∀ j ∈ (Finset.univ : Finset (Fin (k n))), Integrable (fun ω ↦
        a n j * ({y : ℝ | M < |y|}.indicator (fun y ↦ |y|) (Y n j ω) + c n j)) (P n) :=
      fun j _ ↦ ((hindI n j).add (integrable_const (c n j))).const_mul (a n j)
    rw [integral_finsetSum _ hIj]
    calc ∑ j, ∫ ω, a n j * ({y : ℝ | M < |y|}.indicator (fun y ↦ |y|) (Y n j ω) + c n j) ∂P n
        = ∑ j, a n j * (2 * c n j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_add (hindI n j) (integrable_const _), hindF,
            integral_const, probReal_univ, one_smul]
          ring
      _ ≤ ∑ j, a n j * (2 * t) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (by linarith [hct n j]) (ha n j)
      _ = (∑ j, a n j) * (2 * t) := by rw [Finset.sum_mul]
      _ ≤ B' * (2 * t) :=
          mul_le_mul_of_nonneg_right (hBn.trans (le_max_left _ _)) (by linarith)
      _ = 2 * B' * t := by ring
  have hMarkov : ∀ n, ∑ j, a n j ≤ B → (P n).real {ω | ε / 2 ≤ F n ω} < η / 2 := fun n hBn ↦ by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hF0 n)) (hFint n) (ε / 2)
    have hb := hFmean n hBn
    have h2 : (ε / 2) * (P n).real {ω | ε / 2 ≤ F n ω} < (ε / 2) * (η / 2) := by
      calc (ε / 2) * (P n).real {ω | ε / 2 ≤ F n ω} ≤ 2 * B' * t := hm.trans hb
        _ < 2 * B' * (η * ε / (8 * B')) := by
            exact mul_lt_mul_of_pos_left ht (by positivity)
        _ = (ε / 2) * (η / 2) := by field_simp; ring
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  -- pointwise decomposition
  have hTint : ∀ n j, Integrable (fun ω ↦ trunc M (Y n j ω)) (P n) := fun n j ↦
    (MemLp.of_bound (p := 1) ((measurable_trunc M).comp (hYm n j)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_trunc_le hM0 _)).integrable le_rfl
  have hD : ∀ n j, Integrable (fun ω ↦ Y n j ω - trunc M (Y n j ω)) (P n) := fun n j ↦
    (hY1 n j).sub (hTint n j)
  have hEabs : ∀ n j, |∫ ω, (Y n j ω - trunc M (Y n j ω)) ∂P n| ≤ c n j := fun n j ↦ by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    simp_rw [abs_sub_trunc]
    exact hindF n j
  have hsplitE : ∀ n j, ∫ ω, Y n j ω ∂P n =
      ∫ ω, trunc M (Y n j ω) ∂P n + ∫ ω, (Y n j ω - trunc M (Y n j ω)) ∂P n := fun n j ↦ by
    rw [← integral_add (hTint n j) (hD n j)]
    congr 1; ext ω; ring
  have hsub : ∀ n, {ω | ε ≤ ‖∑ j, a n j * (Y n j ω - ∫ x, Y n j x ∂P n)‖} ⊆
      {ω | ε / 2 ≤ ‖∑ j, (Z n j ω - ∫ x, Z n j x ∂P n)‖} ∪ {ω | ε / 2 ≤ F n ω} := by
    intro n ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon hω
    have hEZ : ∀ j, ∫ x, Z n j x ∂P n = a n j * ∫ x, trunc M (Y n j x) ∂P n := fun j ↦
      integral_const_mul _ _
    have hdecomp : ∑ j, a n j * (Y n j ω - ∫ x, Y n j x ∂P n) =
        ∑ j, (Z n j ω - ∫ x, Z n j x ∂P n) +
          ∑ j, a n j * ((Y n j ω - trunc M (Y n j ω)) -
            ∫ x, (Y n j x - trunc M (Y n j x)) ∂P n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hEZ, hsplitE]
      simp only [Z]
      ring
    have htail : |∑ j, a n j * ((Y n j ω - trunc M (Y n j ω)) -
        ∫ x, (Y n j x - trunc M (Y n j x)) ∂P n)| ≤ F n ω := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (ha n j)]
      refine mul_le_mul_of_nonneg_left ?_ (ha n j)
      refine (abs_sub _ _).trans (add_le_add (le_of_eq (abs_sub_trunc M _)) (hEabs n j))
    rw [hdecomp] at hω
    have := abs_add_le (∑ j, (Z n j ω - ∫ x, Z n j x ∂P n))
      (∑ j, a n j * ((Y n j ω - trunc M (Y n j ω)) - ∫ x, (Y n j x - trunc M (Y n j x)) ∂P n))
    linarith [hcon.1, hcon.2]
  filter_upwards [hB, (Metric.tendsto_nhds.mp hZvan) (η / 2) (by positivity)] with n hBn hZn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hZn ⊢
  calc (P n).real {ω | ε ≤ ‖∑ j, a n j * (Y n j ω - ∫ x, Y n j x ∂P n)‖}
      ≤ (P n).real ({ω | ε / 2 ≤ ‖∑ j, (Z n j ω - ∫ x, Z n j x ∂P n)‖} ∪
          {ω | ε / 2 ≤ F n ω}) := measureReal_mono (hsub n) (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hZn (hMarkov n hBn)
    _ = η := add_halves η

/-! ## Replacing influence values by estimates -/

/-- **Cauchy–Schwarz replacement.** For nonnegative weights,
`|∑ w L̂² - ∑ w L²| ≤ 2 √(∑ w L²) √(∑ w (L̂-L)²) + ∑ w (L̂-L)²`. -/
theorem sum_sq_replace {m : ℕ} (w L Lh : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |∑ i, w i * Lh i ^ 2 - ∑ i, w i * L i ^ 2| ≤
      2 * Real.sqrt (∑ i, w i * L i ^ 2) * Real.sqrt (∑ i, w i * (Lh i - L i) ^ 2) +
        ∑ i, w i * (Lh i - L i) ^ 2 := by
  have hid : ∑ i, w i * Lh i ^ 2 - ∑ i, w i * L i ^ 2 =
      2 * ∑ i, (Real.sqrt (w i) * L i) * (Real.sqrt (w i) * (Lh i - L i)) +
        ∑ i, w i * (Lh i - L i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i)
    have hp : Real.sqrt (w i) * L i * (Real.sqrt (w i) * (Lh i - L i)) =
        w i * (L i * (Lh i - L i)) := by
      rw [show Real.sqrt (w i) * L i * (Real.sqrt (w i) * (Lh i - L i)) =
        (Real.sqrt (w i) * Real.sqrt (w i)) * (L i * (Lh i - L i)) by ring, hs]
    rw [hp]
    ring
  have hcs : |∑ i, (Real.sqrt (w i) * L i) * (Real.sqrt (w i) * (Lh i - L i))| ≤
      Real.sqrt (∑ i, w i * L i ^ 2) * Real.sqrt (∑ i, w i * (Lh i - L i) ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))]
    apply Real.abs_le_sqrt
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ Real.sqrt (w i) * L i)
      (fun i ↦ Real.sqrt (w i) * (Lh i - L i))
    simp only [mul_pow, Real.sq_sqrt (hw _)] at h
    exact h
  rw [hid]
  have hnn : 0 ≤ ∑ i, w i * (Lh i - L i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  calc |2 * ∑ i, (Real.sqrt (w i) * L i) * (Real.sqrt (w i) * (Lh i - L i)) +
        ∑ i, w i * (Lh i - L i) ^ 2|
      ≤ |2 * ∑ i, (Real.sqrt (w i) * L i) * (Real.sqrt (w i) * (Lh i - L i))| +
        |∑ i, w i * (Lh i - L i) ^ 2| := abs_add_le _ _
    _ ≤ _ := by
        rw [abs_mul, abs_two, abs_of_nonneg hnn, mul_assoc]
        linarith [mul_le_mul_of_nonneg_left hcs zero_le_two]

/-- **Estimated influence values.** If `∑ w L² → c` and `∑ w (L̂ - L)² → 0` in
probability, then `∑ w L̂² → c` in probability. -/
theorem vanishes_replace {L Lh : (n : ℕ) → Fin (k n) → Ωr n → ℝ} {w : (n : ℕ) → Fin (k n) → ℝ}
    (hw : ∀ n j, 0 ≤ w n j) {c : ℝ}
    (hL : VanishesInProbability P atTop (fun n ω ↦ ∑ j, w n j * L n j ω ^ 2 - c))
    (hD : VanishesInProbability P atTop (fun n ω ↦ ∑ j, w n j * (Lh n j ω - L n j ω) ^ 2)) :
    VanishesInProbability P atTop (fun n ω ↦ ∑ j, w n j * Lh n j ω ^ 2 - c) := by
  intro ε hε
  set K := 2 * Real.sqrt (|c| + 1) + 1 with hK
  have hK0 : 0 < K := by positivity
  set θ := min 1 ((ε / (2 * K)) ^ 2) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hsθ : Real.sqrt θ ≤ ε / (2 * K) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact min_le_right _ _
  have hθs : θ ≤ Real.sqrt θ := by
    have h := Real.sqrt_le_sqrt hθ1
    rw [Real.sqrt_one] at h
    calc θ = Real.sqrt θ * Real.sqrt θ := (Real.mul_self_sqrt hθ0.le).symm
      _ ≤ Real.sqrt θ * 1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = Real.sqrt θ := mul_one _
  have hδ : (0 : ℝ) < min 1 (ε / 2) := lt_min one_pos (by positivity)
  have hsum := (hL _ hδ).add (hD θ hθ0)
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon hω
  obtain ⟨h1, h2⟩ := hcon
  have hD0 : 0 ≤ ∑ j, w n j * (Lh n j ω - L n j ω) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw n j) (sq_nonneg _)
  rw [abs_of_nonneg hD0] at h2
  have hrep := sum_sq_replace (w n) (L n · ω) (Lh n · ω) (hw n)
  have hm1 : |∑ j, w n j * L n j ω ^ 2 - c| < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
  have hm2 : |∑ j, w n j * L n j ω ^ 2 - c| < ε / 2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hLle : ∑ j, w n j * L n j ω ^ 2 ≤ |c| + 1 := by
    have := (abs_lt.mp hm1).2; linarith [le_abs_self c]
  have hsq1 : Real.sqrt (∑ j, w n j * L n j ω ^ 2) ≤ Real.sqrt (|c| + 1) := Real.sqrt_le_sqrt hLle
  have hsq2 : Real.sqrt (∑ j, w n j * (Lh n j ω - L n j ω) ^ 2) ≤ Real.sqrt θ :=
    Real.sqrt_le_sqrt h2.le
  have hbound : 2 * Real.sqrt (∑ j, w n j * L n j ω ^ 2) *
        Real.sqrt (∑ j, w n j * (Lh n j ω - L n j ω) ^ 2) +
        ∑ j, w n j * (Lh n j ω - L n j ω) ^ 2 ≤ K * Real.sqrt θ := by
    have a1 : 2 * Real.sqrt (∑ j, w n j * L n j ω ^ 2) *
        Real.sqrt (∑ j, w n j * (Lh n j ω - L n j ω) ^ 2) ≤
        2 * Real.sqrt (|c| + 1) * Real.sqrt θ := by
      gcongr
    have a2 : ∑ j, w n j * (Lh n j ω - L n j ω) ^ 2 ≤ Real.sqrt θ := h2.le.trans hθs
    rw [hK]; nlinarith
  have hKθ : K * Real.sqrt θ ≤ ε / 2 := by
    calc K * Real.sqrt θ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hsθ hK0.le
      _ = ε / 2 := by field_simp
  have htot : |∑ j, w n j * Lh n j ω ^ 2 - c| ≤
      |∑ j, w n j * Lh n j ω ^ 2 - ∑ j, w n j * L n j ω ^ 2| + |∑ j, w n j * L n j ω ^ 2 - c| := by
    have := abs_add_le (∑ j, w n j * Lh n j ω ^ 2 - ∑ j, w n j * L n j ω ^ 2)
      (∑ j, w n j * L n j ω ^ 2 - c)
    rwa [sub_add_sub_cancel] at this
  linarith

/-- **Square-root ratio.** If `V̂ - c → 0` in probability with `c > 0`, then
`√V̂ / √c - 1 → 0` in probability. -/
theorem vanishes_sqrt_ratio {V : (n : ℕ) → Ωr n → ℝ} {c : ℝ} (hc : 0 < c)
    (hV : VanishesInProbability P atTop (fun n ω ↦ V n ω - c)) :
    VanishesInProbability P atTop (fun n ω ↦ Real.sqrt (V n ω) / Real.sqrt c - 1) := by
  intro ε hε
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hV (ε * c) (by positivity))
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have key : |Real.sqrt (V n ω) - Real.sqrt c| ≤ |V n ω - c| / Real.sqrt c := by
    rw [le_div_iff₀ hsc]
    by_cases hv : 0 ≤ V n ω
    · have hsum : 0 < Real.sqrt (V n ω) + Real.sqrt c := by positivity
      have hid : V n ω - c = (Real.sqrt (V n ω) - Real.sqrt c) * (Real.sqrt (V n ω) + Real.sqrt c) := by
        rw [show (Real.sqrt (V n ω) - Real.sqrt c) * (Real.sqrt (V n ω) + Real.sqrt c) =
          Real.sqrt (V n ω) ^ 2 - Real.sqrt c ^ 2 by ring, Real.sq_sqrt hv, Real.sq_sqrt hc.le]
      rw [hid, abs_mul, abs_of_pos hsum]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (V n ω)]) (abs_nonneg _)
    · push Not at hv
      rw [Real.sqrt_eq_zero'.mpr hv.le, zero_sub, abs_neg, abs_of_pos hsc,
        Real.mul_self_sqrt hc.le, abs_of_neg (by linarith)]
      linarith
  have hrat : |Real.sqrt (V n ω) / Real.sqrt c - 1| = |Real.sqrt (V n ω) - Real.sqrt c| / Real.sqrt c := by
    rw [div_sub_one hsc.ne', abs_div, abs_of_pos hsc]
  rw [hrat] at hω
  have : ε ≤ |V n ω - c| / Real.sqrt c / Real.sqrt c :=
    hω.trans (div_le_div_of_nonneg_right key hsc.le)
  rw [div_div, Real.mul_self_sqrt hc.le, le_div_iff₀ hc] at this
  exact this

end InferenceToolkit
