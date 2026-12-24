/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.MartingaleOrthogonal

/-! # Square sums against conditional variances (Hall–Heyde Theorem 2.23)

For square-integrable `y i` adapted to `F (i+1)` whose conditional variances
`Wᵢ = E[yᵢ² | F i]` have sum at most two almost surely, and for `ε, τ > 0`,

  `P(τ ≤ |∑ yᵢ² - ∑ Wᵢ|) ≤ 32 ε²/τ² + (4/τ) ∑ E[yᵢ²; |yᵢ| > ε]`.

The proof splits `yᵢ² = bᵢ + cᵢ` at `|yᵢ| = ε`. The centered small parts
`bᵢ - E[bᵢ | F i]` are bounded martingale differences, so their sum has second
moment at most `8ε²` (`integral_sq_sum_mds`); the large parts are handled by
Markov's inequality.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace InferenceToolkit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Small part `y² 1{|y| ≤ ε}`. -/
def smallSq (ε y : ℝ) : ℝ := {u : ℝ | |u| ≤ ε}.indicator (fun u ↦ u ^ 2) y
/-- Large part `y² 1{|y| > ε}`. -/
def largeSq (ε y : ℝ) : ℝ := {u : ℝ | ε < |u|}.indicator (fun u ↦ u ^ 2) y

theorem sq_eq_small_add_large (ε y : ℝ) : y ^ 2 = smallSq ε y + largeSq ε y := by
  unfold smallSq largeSq
  by_cases h : |y| ≤ ε
  · rw [Set.indicator_of_mem (show y ∈ {u : ℝ | |u| ≤ ε} from h),
      Set.indicator_of_notMem (show y ∉ {u : ℝ | ε < |u|} from not_lt.mpr h), add_zero]
  · rw [Set.indicator_of_notMem (show y ∉ {u : ℝ | |u| ≤ ε} from h),
      Set.indicator_of_mem (show y ∈ {u : ℝ | ε < |u|} from lt_of_not_ge h), zero_add]

theorem smallSq_nonneg (ε y : ℝ) : 0 ≤ smallSq ε y :=
  Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

theorem largeSq_nonneg (ε y : ℝ) : 0 ≤ largeSq ε y :=
  Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

theorem smallSq_le (ε y : ℝ) : smallSq ε y ≤ ε ^ 2 := by
  unfold smallSq
  by_cases h : |y| ≤ ε
  · rw [Set.indicator_of_mem (show y ∈ {u : ℝ | |u| ≤ ε} from h), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · rw [Set.indicator_of_notMem (show y ∉ {u : ℝ | |u| ≤ ε} from h)]; positivity

theorem measurable_smallSq (ε : ℝ) : Measurable (smallSq ε) :=
  (measurable_id.pow_const 2).indicator (measurableSet_le continuous_abs.measurable measurable_const)

theorem measurable_largeSq (ε : ℝ) : Measurable (largeSq ε) :=
  (measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const continuous_abs.measurable)

theorem largeSq_le_sq (ε y : ℝ) : largeSq ε y ≤ y ^ 2 := by
  have := sq_eq_small_add_large ε y; linarith [smallSq_nonneg ε y]

variable (F : ℕ → MeasurableSpace Ω) (hF : Monotone F) (hFle : ∀ j, F j ≤ mΩ)
  (y : ℕ → Ω → ℝ) (hym : ∀ i, StronglyMeasurable[F (i + 1)] (y i))

include hFle hym in
/-- **Square sums against conditional variances.** -/
theorem qv_row_bound (hF : Monotone F) (hy2 : ∀ i, MemLp (y i) 2 P) (k : ℕ)
    (hW : ∀ᵐ ω ∂P, ∑ i ∈ range k, (P[fun ω ↦ (y i ω) ^ 2 | F i]) ω ≤ 2)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    P.real {ω | τ ≤ |∑ i ∈ range k, (y i ω) ^ 2 -
        ∑ i ∈ range k, (P[fun ω ↦ (y i ω) ^ 2 | F i]) ω|} ≤
      32 * ε ^ 2 / τ ^ 2 + 4 / τ * ∑ i ∈ range k, ∫ ω, largeSq ε (y i ω) ∂P := by
  have hymeas : ∀ i, Measurable (y i) := fun i ↦ ((hym i).mono (hFle _)).measurable
  -- the pieces
  set b : ℕ → Ω → ℝ := fun i ω ↦ smallSq ε (y i ω) with hb
  set c : ℕ → Ω → ℝ := fun i ω ↦ largeSq ε (y i ω) with hc
  set mb : ℕ → Ω → ℝ := fun i ↦ P[b i | F i] with hmb
  set mc : ℕ → Ω → ℝ := fun i ↦ P[c i | F i] with hmc
  have hbm : ∀ i, StronglyMeasurable[F (i + 1)] (b i) := fun i ↦
    ((measurable_smallSq ε).comp (hym i).measurable).stronglyMeasurable
  have hbi : ∀ i, Integrable (b i) P := fun i ↦
    Integrable.of_bound ((hbm i).mono (hFle _)).aestronglyMeasurable (ε ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (smallSq_nonneg _ _)]; exact smallSq_le _ _)
  have hci : ∀ i, Integrable (c i) P := fun i ↦
    (hy2 i).integrable_sq.mono' ((measurable_largeSq ε).comp (hymeas i)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (largeSq_nonneg _ _)]; exact largeSq_le_sq _ _)
  have hsplit : ∀ i, (fun ω ↦ (y i ω) ^ 2) = b i + c i := fun i ↦
    funext fun ω ↦ sq_eq_small_add_large ε (y i ω)
  have hWsplit : ∀ i, P[fun ω ↦ (y i ω) ^ 2 | F i] =ᵐ[P] mb i + mc i := fun i ↦ by
    rw [hsplit i]; exact condExp_add (hbi i) (hci i) _
  have hmb0 : ∀ i, 0 ≤ᵐ[P] mb i := fun i ↦
    condExp_nonneg (ae_of_all _ fun ω ↦ smallSq_nonneg _ _)
  have hmbε : ∀ i, mb i ≤ᵐ[P] fun _ ↦ ε ^ 2 := fun i ↦ by
    have h := condExp_mono (m := F i) (hbi i) (integrable_const (ε ^ 2))
      (ae_of_all _ fun ω ↦ smallSq_le ε (y i ω))
    rwa [condExp_const (hFle i)] at h
  have hmc0 : ∀ i, 0 ≤ᵐ[P] mc i := fun i ↦
    condExp_nonneg (ae_of_all _ fun ω ↦ largeSq_nonneg _ _)
  -- the centered small parts
  set d : ℕ → Ω → ℝ := fun i ω ↦ b i ω - mb i ω with hd
  have hdm : ∀ i, StronglyMeasurable[F (i + 1)] (d i) := fun i ↦
    (hbm i).sub (stronglyMeasurable_condExp.mono (hF (Nat.le_succ i)))
  have hdC : ∀ i, ∀ᵐ ω ∂P, |d i ω| ≤ ε ^ 2 := fun i ↦ by
    filter_upwards [hmb0 i, hmbε i] with ω h0 h1
    simp only [hd, Pi.zero_apply] at h0 h1 ⊢
    rw [abs_le]
    constructor <;> linarith [smallSq_nonneg ε (y i ω), smallSq_le ε (y i ω)]
  have hdmds : ∀ i, P[d i | F i] =ᵐ[P] 0 := fun i ↦ by
    have h := condExp_sub (m := F i) (hbi i) (integrable_condExp (m := F i) (f := b i)) (μ := P)
    rw [condExp_of_stronglyMeasurable (hFle i) stronglyMeasurable_condExp integrable_condExp] at h
    filter_upwards [h] with ω hω
    simp only [hd] at hω ⊢
    rw [show (fun ω ↦ b i ω - mb i ω) = b i - P[b i | F i] from rfl, hω]
    simp
  have hEd : ∫ ω, (∑ i ∈ range k, d i ω) ^ 2 ∂P ≤ 8 * ε ^ 2 := by
    rw [integral_sq_sum_mds F hF hFle d hdm hdC hdmds k]
    have hterm : ∀ i, ∫ ω, (d i ω) ^ 2 ∂P ≤ 4 * ε ^ 2 * ∫ ω, (P[fun ω ↦ (y i ω) ^ 2 | F i]) ω ∂P := by
      intro i
      rw [integral_condExp (hFle i)]
      have hd2 : ∀ᵐ ω ∂P, (d i ω) ^ 2 ≤ 2 * ε ^ 2 * b i ω + 2 * ε ^ 2 * mb i ω := by
        filter_upwards [hmb0 i, hmbε i] with ω h0 h1
        simp only [hd, Pi.zero_apply] at h0 h1 ⊢
        have hb0 := smallSq_nonneg ε (y i ω)
        have hb1 := smallSq_le ε (y i ω)
        nlinarith [sq_nonneg (b i ω + mb i ω)]
      have hint : Integrable (fun ω ↦ 2 * ε ^ 2 * b i ω + 2 * ε ^ 2 * mb i ω) P :=
        ((hbi i).const_mul _).add (integrable_condExp.const_mul _)
      calc ∫ ω, (d i ω) ^ 2 ∂P ≤ ∫ ω, (2 * ε ^ 2 * b i ω + 2 * ε ^ 2 * mb i ω) ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint hd2
        _ = 4 * ε ^ 2 * ∫ ω, b i ω ∂P := by
            rw [integral_add ((hbi i).const_mul _) (integrable_condExp.const_mul _),
              integral_const_mul, integral_const_mul, integral_condExp (hFle i)]
            ring
        _ ≤ 4 * ε ^ 2 * ∫ ω, (y i ω) ^ 2 ∂P := by
            refine mul_le_mul_of_nonneg_left
              (integral_mono (hbi i) (hy2 i).integrable_sq fun ω ↦ ?_) (by positivity)
            have := sq_eq_small_add_large ε (y i ω)
            simp only [hb]
            linarith [largeSq_nonneg ε (y i ω)]
    have hWint : ∀ i, Integrable (P[fun ω ↦ (y i ω) ^ 2 | F i]) P := fun i ↦ integrable_condExp
    calc ∑ i ∈ range k, ∫ ω, (d i ω) ^ 2 ∂P
        ≤ ∑ i ∈ range k, 4 * ε ^ 2 * ∫ ω, (P[fun ω ↦ (y i ω) ^ 2 | F i]) ω ∂P :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 4 * ε ^ 2 * ∫ ω, ∑ i ∈ range k, (P[fun ω ↦ (y i ω) ^ 2 | F i]) ω ∂P := by
          rw [← Finset.mul_sum, integral_finsetSum _ fun i _ ↦ hWint i]
      _ ≤ 4 * ε ^ 2 * ∫ _ω, (2 : ℝ) ∂P :=
          mul_le_mul_of_nonneg_left (integral_mono_ae
            (integrable_finsetSum _ fun i _ ↦ hWint i) (integrable_const 2) hW) (by positivity)
      _ = 8 * ε ^ 2 := by simp; ring
  -- the large parts
  set R : Ω → ℝ := fun ω ↦ ∑ i ∈ range k, (c i ω - mc i ω) with hR
  set A : Ω → ℝ := fun ω ↦ ∑ i ∈ range k, (c i ω + mc i ω) with hA
  have hAint : Integrable A P :=
    integrable_finsetSum _ fun i _ ↦ (hci i).add integrable_condExp
  have hA0 : 0 ≤ᵐ[P] A := by
    have : ∀ᵐ ω ∂P, ∀ i ∈ range k, 0 ≤ mc i ω := by
      exact (Filter.eventually_all_finset _).mpr fun i _ ↦ (hmc0 i).mono fun ω h ↦ by simpa using h
    filter_upwards [this] with ω hω
    exact Finset.sum_nonneg fun i hi ↦ add_nonneg (largeSq_nonneg _ _) (hω i hi)
  have hRA : ∀ᵐ ω ∂P, |R ω| ≤ A ω := by
    have : ∀ᵐ ω ∂P, ∀ i ∈ range k, 0 ≤ mc i ω := by
      exact (Filter.eventually_all_finset _).mpr fun i _ ↦ (hmc0 i).mono fun ω h ↦ by simpa using h
    filter_upwards [this] with ω hω
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_le]
    constructor <;> linarith [largeSq_nonneg ε (y i ω), hω i hi]
  have hEA : ∫ ω, A ω ∂P = 2 * ∑ i ∈ range k, ∫ ω, largeSq ε (y i ω) ∂P := by
    have hIj : ∀ i ∈ range k, Integrable (fun ω ↦ c i ω + mc i ω) P :=
      fun i _ ↦ (hci i).add integrable_condExp
    show ∫ ω, ∑ i ∈ range k, (c i ω + mc i ω) ∂P = _
    rw [integral_finsetSum _ hIj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_add (hci i) integrable_condExp, integral_condExp (hFle i)]
    ring
  -- the decomposition, almost surely
  have hdec : ∀ᵐ ω ∂P, ∑ i ∈ range k, (y i ω) ^ 2 - ∑ i ∈ range k, (P[fun ω ↦ (y i ω) ^ 2 | F i]) ω =
      ∑ i ∈ range k, d i ω + R ω := by
    have : ∀ᵐ ω ∂P, ∀ i ∈ range k,
        (P[fun ω ↦ (y i ω) ^ 2 | F i]) ω = mb i ω + mc i ω := by
      exact (Filter.eventually_all_finset _).mpr fun i _ ↦ (hWsplit i).mono fun ω h ↦ by simpa using h
    filter_upwards [this] with ω hω
    rw [Finset.sum_congr rfl hω]
    simp only [hd, hR, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq_eq_small_add_large ε (y i ω)]
    ring
  -- Markov on both parts
  have hτ2 : 0 < τ / 2 := by positivity
  have hDm : Measurable fun ω ↦ ∑ i ∈ range k, d i ω :=
    Finset.measurable_fun_sum _ fun i _ ↦ ((hdm i).mono (hFle _)).measurable
  have hDint : Integrable (fun ω ↦ (∑ i ∈ range k, d i ω) ^ 2) P := by
    refine Integrable.of_bound (hDm.pow_const 2).aestronglyMeasurable ((k * ε ^ 2) ^ 2) ?_
    have : ∀ᵐ ω ∂P, ∀ i ∈ range k, |d i ω| ≤ ε ^ 2 := by
      exact (Filter.eventually_all_finset _).mpr fun i _ ↦ hdC i
    filter_upwards [this] with ω hω
    have hS : |∑ i ∈ range k, d i ω| ≤ k * ε ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range k, |d i ω| ≤ ∑ _i ∈ range k, ε ^ 2 := Finset.sum_le_sum hω
        _ = k * ε ^ 2 := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (∑ i ∈ range k, d i ω) ^ 2 = |∑ i ∈ range k, d i ω| ^ 2 := (sq_abs _).symm
      _ ≤ (k * ε ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hS 2
  have hP1 : P.real {ω | τ / 2 ≤ |∑ i ∈ range k, d i ω|} ≤ 32 * ε ^ 2 / τ ^ 2 := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) hDint
      ((τ / 2) ^ 2)
    have hset : {ω | τ / 2 ≤ |∑ i ∈ range k, d i ω|} =
        {ω | (τ / 2) ^ 2 ≤ (∑ i ∈ range k, d i ω) ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [← sq_abs (∑ i ∈ range k, d i ω)]
      exact (sq_le_sq₀ hτ2.le (abs_nonneg _)).symm
    rw [hset]
    have h := hm.trans hEd
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hP2 : P.real {ω | τ / 2 ≤ |R ω|} ≤ 4 / τ * ∑ i ∈ range k, ∫ ω, largeSq ε (y i ω) ∂P := by
    have hm := mul_meas_ge_le_integral_of_nonneg hA0 hAint (τ / 2)
    have hsub : {ω | τ / 2 ≤ |R ω|} ≤ᵐ[P] {ω | τ / 2 ≤ A ω} :=
      hRA.mono fun ω h (hω : τ / 2 ≤ |R ω|) ↦ (show τ / 2 ≤ A ω from hω.trans h)
    have h1 : P.real {ω | τ / 2 ≤ |R ω|} ≤ P.real {ω | τ / 2 ≤ A ω} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    rw [hEA] at hm
    have h2 : P.real {ω | τ / 2 ≤ A ω} ≤ 2 * (∑ i ∈ range k, ∫ ω, largeSq ε (y i ω) ∂P) / (τ / 2) := by
      rw [le_div_iff₀ hτ2, mul_comm]; exact hm
    calc _ ≤ _ := h1.trans h2
      _ = 4 / τ * ∑ i ∈ range k, ∫ ω, largeSq ε (y i ω) ∂P := by field_simp; ring
  have hincl : {ω | τ ≤ |∑ i ∈ range k, (y i ω) ^ 2 -
      ∑ i ∈ range k, (P[fun ω ↦ (y i ω) ^ 2 | F i]) ω|} ≤ᵐ[P]
      ({ω | τ / 2 ≤ |∑ i ∈ range k, d i ω|} ∪ {ω | τ / 2 ≤ |R ω|} : Set Ω) := by
    filter_upwards [hdec] with ω hω hmem
    have hmem' : τ ≤ |∑ i ∈ range k, d i ω + R ω| := by rw [← hω]; exact hmem
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    linarith [abs_add_le (∑ i ∈ range k, d i ω) (R ω), hmem']
  calc _ ≤ P.real ({ω | τ / 2 ≤ |∑ i ∈ range k, d i ω|} ∪ {ω | τ / 2 ≤ |R ω|}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hincl)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hP1 hP2

end InferenceToolkit
