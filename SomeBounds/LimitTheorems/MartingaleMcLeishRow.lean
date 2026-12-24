/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.MartingaleProduct
public import SomeBounds.LimitTheorems.MartingaleBounds
public import Mathlib.MeasureTheory.Function.L2Space

/-! # One row of the McLeish argument

Fix a probability space, a filtration `F` and a martingale difference sequence
`x i` (`F (i+1)`-measurable, square integrable, `E[x i | F i] = 0`). Stop it once
its running square sum exceeds two: `z i = stopSq (x · ω) i`.

* `stopped_mds`: the stopped sequence is again a martingale difference sequence.
* `integral_mcleish_stopped`: `E ∏_{i<k} (1 + i t zᵢ) = 1`, with
  `‖∏_{i<j}(1 + i t zᵢ)‖² ≤ e^{2t²}(1 + t² D)`, `D = 1 + ∑ xᵢ² 1{|xᵢ| > 1}`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace InferenceToolkit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The stopped increments `zᵢ(ω) = stopSq (x · ω) i`. -/
def stopRow (x : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := stopSq (fun l ↦ x l ω) i

/-- The square bound `D = 1 + ∑_{i<k} xᵢ² 1{|xᵢ| > 1}`. -/
def sqBound (x : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  1 + ∑ i ∈ range k, {y : ℝ | 1 < |y|}.indicator (fun y ↦ y ^ 2) (x i ω)

theorem sq_le_sqBound (x : ℕ → Ω → ℝ) {k i : ℕ} (hi : i < k) (ω : Ω) :
    (x i ω) ^ 2 ≤ sqBound x k ω := by
  unfold sqBound
  have hnn : ∀ l ∈ range k, 0 ≤ {y : ℝ | 1 < |y|}.indicator (fun y ↦ y ^ 2) (x l ω) :=
    fun l _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  by_cases h : 1 < |x i ω|
  · have := single_le_sum hnn (mem_range.mpr hi)
    rw [Set.indicator_of_mem (show x i ω ∈ {y : ℝ | 1 < |y|} from h)] at this
    linarith
  · have h1 : (x i ω) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x i ω), not_lt.mp h]
    linarith [sum_nonneg hnn]

theorem sqBound_nonneg (x : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : 0 ≤ sqBound x k ω := by
  unfold sqBound
  have := sum_nonneg fun l (_ : l ∈ range k) ↦
    Set.indicator_nonneg (fun y (_ : y ∈ {y : ℝ | 1 < |y|}) ↦ sq_nonneg y) (x l ω)
  linarith

section Filtration

variable (F : ℕ → MeasurableSpace Ω) (hF : Monotone F) (hFle : ∀ j, F j ≤ mΩ)
  (x : ℕ → Ω → ℝ) (hxm : ∀ i, StronglyMeasurable[F (i + 1)] (x i))

include hF hxm in
theorem measurable_prefixSq (i : ℕ) :
    Measurable[F i] (fun ω ↦ prefixSq (fun l ↦ x l ω) i) := by
  unfold prefixSq
  refine Finset.measurable_fun_sum _ fun l hl ↦ ?_
  exact ((hxm l).measurable.mono (hF (Nat.succ_le_of_lt (mem_range.mp hl))) le_rfl).pow_const 2

/-- The stopping indicator `1{∑_{l<i} xₗ² ≤ 2}`. -/
def stopInd (i : ℕ) (ω : Ω) : ℝ := if prefixSq (fun l ↦ x l ω) i ≤ 2 then 1 else 0

include hF hxm in
theorem stronglyMeasurable_stopInd (i : ℕ) : StronglyMeasurable[F i] (stopInd x i) := by
  refine Measurable.stronglyMeasurable ?_
  exact Measurable.ite (measurableSet_le (measurable_prefixSq F hF x hxm i) measurable_const)
    measurable_const measurable_const

theorem stopRow_eq (i : ℕ) (ω : Ω) : stopRow x i ω = stopInd x i ω * x i ω := by
  unfold stopRow stopSq stopInd
  split_ifs <;> simp

theorem abs_stopRow_le (i : ℕ) (ω : Ω) : |stopRow x i ω| ≤ |x i ω| := by
  unfold stopRow stopSq
  split_ifs <;> simp

include hF hxm in
theorem stronglyMeasurable_stopRow (i : ℕ) : StronglyMeasurable[F (i + 1)] (stopRow x i) := by
  have h := ((stronglyMeasurable_stopInd F hF x hxm i).mono (hF (Nat.le_succ i))).mul (hxm i)
  have heq : stopRow x i = stopInd x i * x i := funext fun ω ↦ stopRow_eq x i ω
  rw [heq]
  exact h

omit [IsProbabilityMeasure P] in
include hF hFle hxm in
theorem memLp_stopRow (hx2 : ∀ i, MemLp (x i) 2 P) (i : ℕ) : MemLp (stopRow x i) 2 P :=
  (hx2 i).mono ((stronglyMeasurable_stopRow F hF x hxm i).mono (hFle _)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_stopRow_le x i ω)

include hF hFle hxm in
/-- **The stopped sequence is a martingale difference sequence.** -/
theorem stopped_mds (hx2 : ∀ i, MemLp (x i) 2 P) (hmds : ∀ i, P[x i | F i] =ᵐ[P] 0) (i : ℕ) :
    P[stopRow x i | F i] =ᵐ[P] 0 := by
  have hA := stronglyMeasurable_stopInd F hF x hxm i
  have hxi : Integrable (x i) P := (hx2 i).integrable one_le_two
  have hAx : Integrable (stopInd x i * x i) P := by
    refine hxi.mono ((hA.mono (hFle i)).aestronglyMeasurable.mul hxi.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.mul_apply, norm_mul]
    unfold stopInd
    split_ifs <;> simp
  have hpull := condExp_mul_of_stronglyMeasurable_left hA hAx hxi (μ := P)
  have heq : stopRow x i = stopInd x i * x i := funext fun ω ↦ stopRow_eq x i ω
  rw [heq]
  filter_upwards [hpull, hmds i] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]
  simp

/-- The norm of the stopped McLeish product. -/
theorem norm_sq_mcleish_stopRow_le (t : ℝ) {k j : ℕ} (hj : j ≤ k) (ω : Ω) :
    ‖mcleish t (stopRow x) j ω‖ ^ 2 ≤ Real.exp (2 * t ^ 2) * (1 + t ^ 2 * sqBound x k ω) := by
  have hnorm : ‖mcleish t (stopRow x) j ω‖ ^ 2 =
      ∏ i ∈ range j, (1 + t ^ 2 * (stopSq (fun l ↦ x l ω) i) ^ 2) := by
    unfold mcleish
    rw [norm_prod, ← prod_pow]
    refine prod_congr rfl fun i _ ↦ ?_
    have h : (1 : ℂ) + Complex.I * t * (stopRow x i ω : ℂ) =
        1 + Complex.I * ((t * stopRow x i ω : ℝ) : ℂ) := by push_cast; ring
    rw [h, norm_one_add_I_mul, Real.sq_sqrt (by positivity)]
    simp [stopRow, mul_pow]
  rw [hnorm]
  exact stopped_prod_le (fun l ↦ x l ω) t (sqBound x k ω) j (sqBound_nonneg x k ω)
    (fun i hi ↦ sq_le_sqBound x (lt_of_lt_of_le hi hj) ω)

include hFle hxm in
theorem integrable_sqBound (hx2 : ∀ i, MemLp (x i) 2 P) (k : ℕ) :
    Integrable (sqBound x k) P := by
  unfold sqBound
  refine (integrable_const 1).add (integrable_finsetSum _ fun i _ ↦ ?_)
  have hm : Measurable (x i) := ((hxm i).mono (hFle _)).measurable
  have : (fun ω ↦ {y : ℝ | 1 < |y|}.indicator (fun y ↦ y ^ 2) (x i ω)) =
      {ω | 1 < |x i ω|}.indicator (fun ω ↦ (x i ω) ^ 2) := rfl
  rw [this]
  exact (hx2 i).integrable_sq.indicator
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hm))

include hF hxm in
theorem stronglyMeasurable_mcleish_stopped (t : ℝ) (j : ℕ) :
    StronglyMeasurable[F j] (mcleish t (stopRow x) j) := by
  unfold mcleish
  refine Finset.stronglyMeasurable_fun_prod _ fun i hi ↦ ?_
  have h := (stronglyMeasurable_stopRow F hF x hxm i).mono (hF (Nat.succ_le_of_lt (mem_range.mp hi)))
  exact (show Continuous fun r : ℝ ↦ 1 + Complex.I * t * (r : ℂ) by fun_prop).comp_stronglyMeasurable h

include hF hFle hxm in
theorem memLp_mcleish_stopped (hx2 : ∀ i, MemLp (x i) 2 P) (t : ℝ) {k j : ℕ} (hj : j ≤ k) :
    MemLp (mcleish t (stopRow x) j) 2 P := by
  have hG : Integrable (fun ω ↦ Real.exp (2 * t ^ 2) * (1 + t ^ 2 * sqBound x k ω)) P :=
    ((integrable_const 1).add ((integrable_sqBound F hFle x hxm hx2 k).const_mul _)).const_mul _
  have hTm := stronglyMeasurable_mcleish_stopped F hF x hxm t j
  refine (memLp_two_iff_integrable_sq_norm (hTm.mono (hFle j)).aestronglyMeasurable).mpr ?_
  refine hG.mono' ((hTm.mono (hFle j)).aestronglyMeasurable.norm.pow 2)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_sq_mcleish_stopRow_le x t hj ω

include hF hFle hxm in
/-- **`E ∏_{i<k}(1 + i t zᵢ) = 1` for the stopped sequence.** -/
theorem integral_mcleish_stopped (hx2 : ∀ i, MemLp (x i) 2 P)
    (hmds : ∀ i, P[x i | F i] =ᵐ[P] 0) (t : ℝ) (k : ℕ) :
    ∫ ω, mcleish t (stopRow x) k ω ∂P = 1 := by
  have hz2 := memLp_stopRow F hF hFle x hxm hx2
  have hzm := stronglyMeasurable_stopRow F hF x hxm
  have hG : Integrable (fun ω ↦ Real.exp (2 * t ^ 2) * (1 + t ^ 2 * sqBound x k ω)) P :=
    ((integrable_const 1).add ((integrable_sqBound F hFle x hxm hx2 k).const_mul _)).const_mul _
  -- partial products are measurable
  have hTm : ∀ j, StronglyMeasurable[F j] (mcleish t (stopRow x) j) := by
    intro j
    unfold mcleish
    refine Finset.stronglyMeasurable_fun_prod _ fun i hi ↦ ?_
    have h := (hzm i).mono (hF (Nat.succ_le_of_lt (mem_range.mp hi)))
    exact (show Continuous fun r : ℝ ↦ 1 + Complex.I * t * (r : ℂ) by fun_prop).comp_stronglyMeasurable h
  have hTL2 : ∀ j ≤ k, MemLp (mcleish t (stopRow x) j) 2 P := by
    intro j hj
    refine (memLp_two_iff_integrable_sq_norm ((hTm j).mono (hFle j)).aestronglyMeasurable).mpr ?_
    refine hG.mono' (((hTm j).mono (hFle j)).aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact norm_sq_mcleish_stopRow_le x t hj ω
  refine integral_mcleish_of_integrable F hF hFle (stopRow x) hzm
    (fun i ↦ (hz2 i).integrable one_le_two) (stopped_mds F hF hFle x hxm hx2 hmds) t k
    (fun j hj ↦ (hTL2 j hj.le).integrable one_le_two) (fun j hj ↦ ?_)
  -- `|z T| ≤ (z² + ‖T‖²)/2`
  have hzc : AEStronglyMeasurable (fun ω ↦ (stopRow x j ω : ℂ)) P :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable ((hzm j).mono (hFle _))).aestronglyMeasurable
  have hT2 : Integrable (fun ω ↦ ‖mcleish t (stopRow x) j ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm ((hTm j).mono (hFle j)).aestronglyMeasurable).mp
      (hTL2 j hj.le)
  refine (((hz2 j).integrable_sq.add hT2).div_const 2).mono'
    (hzc.mul ((hTm j).mono (hFle j)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := two_mul_le_add_sq |stopRow x j ω| ‖mcleish t (stopRow x) j ω‖
  rw [sq_abs] at this
  simp only [Pi.add_apply]
  linarith

end Filtration

end InferenceToolkit
