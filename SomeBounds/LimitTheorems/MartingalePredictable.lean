/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.MartingaleQV
public import SomeBounds.LimitTheorems.MartingaleMcLeishRow

/-! # Stopping at a predictable time

For a martingale difference sequence `x i` with conditional variances
`vᵢ = E[xᵢ² | F i]`, keep `xᵢ` while `∑_{l ≤ i} vₗ⁺ ≤ 2`:
`yᵢ = aᵢ xᵢ` with the `F i`-measurable indicator `aᵢ = 1{∑_{l ≤ i} vₗ⁺ ≤ 2}`.

* `predStop_mds`: `y` is again a martingale difference sequence.
* `condExp_sq_predStop`, `condExp_largeSq_predStop`: its conditional variances
  and conditional Lindeberg terms are `aᵢ vᵢ` and `aᵢ E[xᵢ² 1{|xᵢ|>ε} | F i]`.
* `sum_predInd_mul_le`: `∑ aᵢ vᵢ⁺ ≤ 2` pointwise.
* `predInd_eq_one`: on `∑_{i<k} vᵢ⁺ ≤ 2` every `aᵢ = 1`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace InferenceToolkit

/-- The predictable stopping indicator for a nonnegative sequence. -/
def predIndSeq (w : ℕ → ℝ) (i : ℕ) : ℝ := if ∑ l ∈ range (i + 1), w l ≤ 2 then 1 else 0

theorem predIndSeq_mem (w : ℕ → ℝ) (i : ℕ) : predIndSeq w i = 0 ∨ predIndSeq w i = 1 := by
  unfold predIndSeq; split_ifs <;> simp

theorem sum_predIndSeq_mul_le (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    ∑ i ∈ range k, predIndSeq w i * w i ≤ 2 := by
  have key : ∀ m,
      (∑ i ∈ range m, predIndSeq w i * w i = ∑ l ∈ range m, w l ∧ ∑ l ∈ range m, w l ≤ 2) ∨
      (∑ i ∈ range m, predIndSeq w i * w i ≤ 2 ∧ 2 < ∑ l ∈ range m, w l) := by
    intro m
    induction m with
    | zero => left; simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ]
      rcases ih with ⟨heq, hle⟩ | ⟨hle, hgt⟩
      · by_cases h : ∑ l ∈ range (m + 1), w l ≤ 2
        · have ha : predIndSeq w m = 1 := by simp [predIndSeq, h]
          rw [sum_range_succ] at h
          left; rw [ha, heq]; exact ⟨by ring, h⟩
        · have ha : predIndSeq w m = 0 := by simp [predIndSeq, h]
          rw [sum_range_succ] at h
          right; rw [ha, heq]; exact ⟨by linarith, lt_of_not_ge h⟩
      · have h : ¬ ∑ l ∈ range (m + 1), w l ≤ 2 := by
          rw [sum_range_succ]; push Not; linarith [hw m]
        have ha : predIndSeq w m = 0 := by simp [predIndSeq, h]
        right; rw [ha]; exact ⟨by linarith, by linarith [hw m]⟩
  rcases key k with ⟨heq, hle⟩ | ⟨hle, _⟩
  · rw [heq]; exact hle
  · exact hle

theorem predIndSeq_eq_one (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {k : ℕ}
    (h : ∑ l ∈ range k, w l ≤ 2) {i : ℕ} (hi : i < k) : predIndSeq w i = 1 := by
  unfold predIndSeq
  have : ∑ l ∈ range (i + 1), w l ≤ ∑ l ∈ range k, w l :=
    Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hi) fun l _ _ ↦ hw l
  simp [this.trans h]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Row

variable (F : ℕ → MeasurableSpace Ω) (hF : Monotone F) (hFle : ∀ j, F j ≤ mΩ)
  (x : ℕ → Ω → ℝ) (hxm : ∀ i, StronglyMeasurable[F (i + 1)] (x i))

/-- Conditional variances `vᵢ = E[xᵢ² | F i]`. -/
def condVarSeq (i : ℕ) : Ω → ℝ := P[fun ω ↦ (x i ω) ^ 2 | F i]

/-- Positive parts of the conditional variances. -/
def condVarPos (i : ℕ) (ω : Ω) : ℝ := max (condVarSeq (P := P) F x i ω) 0

/-- The predictable stopping indicator `aᵢ`. -/
def predInd (i : ℕ) (ω : Ω) : ℝ := predIndSeq (fun l ↦ condVarPos (P := P) F x l ω) i

/-- The stopped sequence `yᵢ = aᵢ xᵢ`. -/
def predStop (i : ℕ) (ω : Ω) : ℝ := predInd (P := P) F x i ω * x i ω

include hF in
theorem stronglyMeasurable_predInd (i : ℕ) : StronglyMeasurable[F i] (predInd (P := P) F x i) := by
  refine Measurable.stronglyMeasurable ?_
  have hsum : Measurable[F i] fun ω ↦ ∑ l ∈ range (i + 1), condVarPos (P := P) F x l ω := by
    refine Finset.measurable_fun_sum _ fun l hl ↦ ?_
    have h : Measurable[F l] (condVarSeq (P := P) F x l) := stronglyMeasurable_condExp.measurable
    exact (h.mono (hF (Nat.lt_succ_iff.mp (mem_range.mp hl))) le_rfl).max measurable_const
  exact Measurable.ite (measurableSet_le hsum measurable_const) measurable_const measurable_const

theorem predInd_mem (i : ℕ) (ω : Ω) :
    predInd (P := P) F x i ω = 0 ∨ predInd (P := P) F x i ω = 1 :=
  predIndSeq_mem _ i

theorem abs_predStop_le (i : ℕ) (ω : Ω) : |predStop (P := P) F x i ω| ≤ |x i ω| := by
  unfold predStop
  rcases predInd_mem (P := P) F x i ω with h | h <;> rw [h] <;> simp

include hF hxm in
theorem stronglyMeasurable_predStop (i : ℕ) :
    StronglyMeasurable[F (i + 1)] (predStop (P := P) F x i) :=
  ((stronglyMeasurable_predInd (P := P) F hF x i).mono (hF (Nat.le_succ i))).mul (hxm i)

include hF hFle hxm in
theorem memLp_predStop (hx2 : ∀ i, MemLp (x i) 2 P) (i : ℕ) :
    MemLp (predStop (P := P) F x i) 2 P :=
  (hx2 i).mono ((stronglyMeasurable_predStop (P := P) F hF x hxm i).mono (hFle _)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_predStop_le (P := P) F x i ω)

include hF hFle in
/-- Pull an indicator measurable for `F i` out of a conditional expectation. -/
theorem condExp_predInd_mul [IsProbabilityMeasure P] (i : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    P[fun ω ↦ predInd (P := P) F x i ω * f ω | F i] =ᵐ[P]
      fun ω ↦ predInd (P := P) F x i ω * (P[f | F i]) ω := by
  have hA := stronglyMeasurable_predInd (P := P) F hF x i
  have hAf : Integrable (predInd (P := P) F x i * f) P := by
    refine hf.mono ((hA.mono (hFle i)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.mul_apply, norm_mul]
    rcases predInd_mem (P := P) F x i ω with h | h <;> rw [h] <;> simp
  exact condExp_mul_of_stronglyMeasurable_left hA hAf hf

include hF hFle in
/-- **The predictably stopped sequence is a martingale difference sequence.** -/
theorem predStop_mds [IsProbabilityMeasure P] (hx2 : ∀ i, MemLp (x i) 2 P) (hmds : ∀ i, P[x i | F i] =ᵐ[P] 0) (i : ℕ) :
    P[predStop (P := P) F x i | F i] =ᵐ[P] 0 := by
  have h := condExp_predInd_mul (P := P) F hF hFle x i ((hx2 i).integrable one_le_two)
  filter_upwards [h, hmds i] with ω h1 h2
  rw [show predStop (P := P) F x i = fun ω ↦ predInd (P := P) F x i ω * x i ω from rfl, h1, h2]
  simp

include hF hFle in
theorem condExp_sq_predStop [IsProbabilityMeasure P] (hx2 : ∀ i, MemLp (x i) 2 P) (i : ℕ) :
    P[fun ω ↦ (predStop (P := P) F x i ω) ^ 2 | F i] =ᵐ[P]
      fun ω ↦ predInd (P := P) F x i ω * condVarSeq (P := P) F x i ω := by
  have heq : (fun ω ↦ (predStop (P := P) F x i ω) ^ 2) =
      fun ω ↦ predInd (P := P) F x i ω * (x i ω) ^ 2 := by
    ext ω
    unfold predStop
    rcases predInd_mem (P := P) F x i ω with h | h <;> rw [h] <;> ring
  rw [heq]
  exact condExp_predInd_mul (P := P) F hF hFle x i (hx2 i).integrable_sq

include hF hFle hxm in
theorem condExp_largeSq_predStop [IsProbabilityMeasure P] (hx2 : ∀ i, MemLp (x i) 2 P) {ε : ℝ} (hε : 0 ≤ ε) (i : ℕ) :
    P[fun ω ↦ largeSq ε (predStop (P := P) F x i ω) | F i] =ᵐ[P]
      fun ω ↦ predInd (P := P) F x i ω * (P[fun ω ↦ largeSq ε (x i ω) | F i]) ω := by
  have heq : (fun ω ↦ largeSq ε (predStop (P := P) F x i ω)) =
      fun ω ↦ predInd (P := P) F x i ω * largeSq ε (x i ω) := by
    ext ω
    unfold predStop
    rcases predInd_mem (P := P) F x i ω with h | h <;> rw [h]
    · simp only [zero_mul]
      unfold largeSq
      rw [Set.indicator_of_notMem (by simpa using hε)]
    · simp
  rw [heq]
  have hm : Measurable (x i) := ((hxm i).mono (hFle _)).measurable
  refine condExp_predInd_mul (P := P) F hF hFle x i ?_
  exact (hx2 i).integrable_sq.mono' ((measurable_largeSq ε).comp hm).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (largeSq_nonneg _ _)]; exact largeSq_le_sq _ _)

theorem sum_predInd_mul_le (k : ℕ) (ω : Ω) :
    ∑ i ∈ range k, predInd (P := P) F x i ω * condVarPos (P := P) F x i ω ≤ 2 :=
  sum_predIndSeq_mul_le _ (fun _ ↦ le_max_right _ _) k

theorem predInd_eq_one {k : ℕ} {ω : Ω}
    (h : ∑ l ∈ range k, condVarPos (P := P) F x l ω ≤ 2) {i : ℕ} (hi : i < k) :
    predInd (P := P) F x i ω = 1 :=
  predIndSeq_eq_one _ (fun _ ↦ le_max_right _ _) h hi

theorem condVarSeq_nonneg (i : ℕ) : 0 ≤ᵐ[P] condVarSeq (P := P) F x i :=
  condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)

theorem condVarPos_ae_eq (i : ℕ) : condVarPos (P := P) F x i =ᵐ[P] condVarSeq (P := P) F x i := by
  filter_upwards [condVarSeq_nonneg (P := P) F x i] with ω hω
  exact max_eq_left hω

end Row

end InferenceToolkit
