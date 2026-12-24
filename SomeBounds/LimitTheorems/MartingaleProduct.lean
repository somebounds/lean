/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # P6 spike: the McLeish product has expectation one

For a martingale difference sequence `x i` (with `x i` measurable for `F (i+1)`
and `E[x i | F i] = 0`), the complex product `Tⱼ = ∏_{i<j} (1 + i t xᵢ)` satisfies
`E T_k = 1`, provided each partial product `Tⱼ` (`j < k`) is bounded.

The conditional-expectation step uses Mathlib's bilinear pull-out
`condExp_stronglyMeasurable_bilin_of_bound` with the real-bilinear map
`ℂ × ℝ → ℂ, (z, r) ↦ r • z`; no splitting into real and imaginary parts is needed.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace InferenceToolkit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The real-bilinear map `(z, r) ↦ r • z` on `ℂ × ℝ`. -/
def smulRight : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip

theorem smulRight_apply (z : ℂ) (r : ℝ) : smulRight z r = (r : ℂ) * z := by
  simp [smulRight, Complex.real_smul]

/-- **One-step orthogonality.** A bounded complex variable measurable for `m`
is orthogonal to a real martingale difference with respect to `m`. -/
theorem integral_mul_mds {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {T : Ω → ℂ} {x : Ω → ℝ}
    (hT : StronglyMeasurable[m] T) {c : ℝ} (hTb : ∀ᵐ ω ∂P, ‖T ω‖ ≤ c)
    (hx : Integrable x P) (hmds : P[x | m] =ᵐ[P] 0) :
    ∫ ω, (x ω : ℂ) * T ω ∂P = 0 := by
  have hpull := condExp_stronglyMeasurable_bilin_of_bound smulRight hm hT hx c hTb
  have hzero : (fun ω ↦ smulRight (T ω) ((P[x | m]) ω)) =ᵐ[P] 0 := by
    filter_upwards [hmds] with ω hω
    simp [hω]
  calc ∫ ω, (x ω : ℂ) * T ω ∂P = ∫ ω, smulRight (T ω) (x ω) ∂P := by
        simp only [smulRight_apply]
    _ = ∫ ω, (P[fun ω ↦ smulRight (T ω) (x ω) | m]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, smulRight (T ω) ((P[x | m]) ω) ∂P := integral_congr_ae hpull
    _ = 0 := by rw [integral_congr_ae hzero]; simp

/-- The McLeish product `∏_{i<j} (1 + i t xᵢ)`. -/
def mcleish (t : ℝ) (x : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℂ :=
  ∏ i ∈ Finset.range j, (1 + Complex.I * t * (x i ω : ℂ))

/-- **`E ∏(1 + i t xᵢ) = 1`.** -/
theorem integral_mcleish (F : ℕ → MeasurableSpace Ω) (hF : Monotone F) (hFle : ∀ j, F j ≤ mΩ)
    (x : ℕ → Ω → ℝ) (hxm : ∀ i, StronglyMeasurable[F (i + 1)] (x i))
    (hxi : ∀ i, Integrable (x i) P) (hmds : ∀ i, P[x i | F i] =ᵐ[P] 0) (t : ℝ) (k : ℕ)
    (hbound : ∀ j < k, ∃ c, ∀ᵐ ω ∂P, ‖mcleish t x j ω‖ ≤ c) :
    ∫ ω, mcleish t x k ω ∂P = 1 := by
  -- partial products are measurable for the current σ-algebra
  have hfac : ∀ i j, i < j →
      StronglyMeasurable[F j] (fun ω ↦ 1 + Complex.I * t * (x i ω : ℂ)) := by
    intro i j hij
    have h := (hxm i).mono (hF (Nat.succ_le_of_lt hij))
    exact (show Continuous fun r : ℝ ↦ 1 + Complex.I * t * (r : ℂ) by fun_prop).comp_stronglyMeasurable h
  have hTm : ∀ j, StronglyMeasurable[F j] (mcleish t x j) := by
    intro j
    unfold mcleish
    exact Finset.stronglyMeasurable_fun_prod _ fun i hi ↦ hfac i j (Finset.mem_range.mp hi)
  induction k with
  | zero => simp [mcleish]
  | succ k ih =>
    obtain ⟨c, hc⟩ := hbound k (Nat.lt_succ_self k)
    have hstep : ∀ ω, mcleish t x (k + 1) ω =
        mcleish t x k ω + Complex.I * t * ((x k ω : ℂ) * mcleish t x k ω) := by
      intro ω
      simp only [mcleish, Finset.prod_range_succ]
      ring
    have hTint : Integrable (mcleish t x k) P :=
      Integrable.of_bound ((hTm k).mono (hFle k)).aestronglyMeasurable c hc
    have hxT : Integrable (fun ω ↦ (x k ω : ℂ) * mcleish t x k ω) P := by
      have h := (hxi k).ofReal (𝕜 := ℂ)
      exact h.mul_of_top_left (memLp_top_of_bound
        ((hTm k).mono (hFle k)).aestronglyMeasurable c hc) |>.congr
        (ae_of_all _ fun ω ↦ by simp)
    simp_rw [hstep]
    rw [integral_add hTint (hxT.const_mul _), integral_const_mul,
      integral_mul_mds (hFle k) (hTm k) hc (hxi k) (hmds k), mul_zero, add_zero]
    exact ih (fun j hj ↦ hbound j (Nat.lt_succ_of_lt hj))

/-- One-step orthogonality without a bound: only integrability of the product. -/
theorem integral_mul_mds_of_integrable {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {T : Ω → ℂ}
    {x : Ω → ℝ} (hT : StronglyMeasurable[m] T)
    (hTx : Integrable (fun ω ↦ (x ω : ℂ) * T ω) P)
    (hx : Integrable x P) (hmds : P[x | m] =ᵐ[P] 0) :
    ∫ ω, (x ω : ℂ) * T ω ∂P = 0 := by
  have hTx' : Integrable (fun ω ↦ smulRight (T ω) (x ω)) P := by
    simpa only [smulRight_apply] using hTx
  have hpull := condExp_bilin_of_stronglyMeasurable_left smulRight hT hTx' hx (μ := P)
  have hzero : (fun ω ↦ smulRight (T ω) ((P[x | m]) ω)) =ᵐ[P] 0 := by
    filter_upwards [hmds] with ω hω
    simp [hω]
  calc ∫ ω, (x ω : ℂ) * T ω ∂P = ∫ ω, smulRight (T ω) (x ω) ∂P := by
        simp only [smulRight_apply]
    _ = ∫ ω, (P[fun ω ↦ smulRight (T ω) (x ω) | m]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, smulRight (T ω) ((P[x | m]) ω) ∂P := integral_congr_ae hpull
    _ = 0 := by rw [integral_congr_ae hzero]; simp

/-- Real one-step orthogonality: `E[T x] = 0` for `T` measurable for `m` when
`E[x | m] = 0` and `T x` is integrable. -/
theorem integral_mul_mds_real {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {T x : Ω → ℝ}
    (hT : StronglyMeasurable[m] T) (hTx : Integrable (T * x) P)
    (hx : Integrable x P) (hmds : P[x | m] =ᵐ[P] 0) :
    ∫ ω, T ω * x ω ∂P = 0 := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hT hTx hx (μ := P)
  calc ∫ ω, T ω * x ω ∂P = ∫ ω, (T * x) ω ∂P := rfl
    _ = ∫ ω, (P[T * x | m]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (T * P[x | m]) ω ∂P := integral_congr_ae hpull
    _ = 0 := by
        rw [integral_congr_ae (g := 0) ?_]
        · simp
        filter_upwards [hmds] with ω hω
        simp [hω]

/-- **`E ∏(1 + i t xᵢ) = 1` under integrability.** Each partial product times the
next increment must be integrable. -/
theorem integral_mcleish_of_integrable (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    (hFle : ∀ j, F j ≤ mΩ)
    (x : ℕ → Ω → ℝ) (hxm : ∀ i, StronglyMeasurable[F (i + 1)] (x i))
    (hxi : ∀ i, Integrable (x i) P) (hmds : ∀ i, P[x i | F i] =ᵐ[P] 0) (t : ℝ) (k : ℕ)
    (hTi : ∀ j < k, Integrable (mcleish t x j) P)
    (hTx : ∀ j < k, Integrable (fun ω ↦ (x j ω : ℂ) * mcleish t x j ω) P) :
    ∫ ω, mcleish t x k ω ∂P = 1 := by
  have hfac : ∀ i j, i < j →
      StronglyMeasurable[F j] (fun ω ↦ 1 + Complex.I * t * (x i ω : ℂ)) := by
    intro i j hij
    have h := (hxm i).mono (hF (Nat.succ_le_of_lt hij))
    exact (show Continuous fun r : ℝ ↦ 1 + Complex.I * t * (r : ℂ) by fun_prop).comp_stronglyMeasurable h
  have hTm : ∀ j, StronglyMeasurable[F j] (mcleish t x j) := by
    intro j
    unfold mcleish
    exact Finset.stronglyMeasurable_fun_prod _ fun i hi ↦ hfac i j (Finset.mem_range.mp hi)
  induction k with
  | zero => simp [mcleish]
  | succ k ih =>
    have hstep : ∀ ω, mcleish t x (k + 1) ω =
        mcleish t x k ω + Complex.I * t * ((x k ω : ℂ) * mcleish t x k ω) := by
      intro ω
      simp only [mcleish, Finset.prod_range_succ]
      ring
    simp_rw [hstep]
    rw [integral_add (hTi k (Nat.lt_succ_self k)) ((hTx k (Nat.lt_succ_self k)).const_mul _),
      integral_const_mul, integral_mul_mds_of_integrable (hFle k) (hTm k)
        (hTx k (Nat.lt_succ_self k)) (hxi k) (hmds k), mul_zero, add_zero]
    exact ih (fun j hj ↦ hTi j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hTx j (Nat.lt_succ_of_lt hj))

end InferenceToolkit
