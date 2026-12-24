/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.MartingaleProduct

/-! # Orthogonality of bounded martingale differences

For a martingale difference sequence `d i` (`F (i+1)`-measurable,
`E[d i | F i] = 0`) bounded by a constant, `E (∑_{i<k} dᵢ)² = ∑_{i<k} E dᵢ²`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace InferenceToolkit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_sq_sum_mds (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    (hFle : ∀ j, F j ≤ mΩ) (d : ℕ → Ω → ℝ) (hdm : ∀ i, StronglyMeasurable[F (i + 1)] (d i))
    {C : ℝ} (hdC : ∀ i, ∀ᵐ ω ∂P, |d i ω| ≤ C) (hmds : ∀ i, P[d i | F i] =ᵐ[P] 0) (k : ℕ) :
    ∫ ω, (∑ i ∈ range k, d i ω) ^ 2 ∂P = ∑ i ∈ range k, ∫ ω, (d i ω) ^ 2 ∂P := by
  have hdi : ∀ i, Integrable (d i) P := fun i ↦
    Integrable.of_bound ((hdm i).mono (hFle _)).aestronglyMeasurable C
      ((hdC i).mono fun ω h ↦ by rwa [Real.norm_eq_abs])
  have hprod : ∀ i j, Integrable (fun ω ↦ d i ω * d j ω) P := fun i j ↦
    Integrable.of_bound (((hdm i).mono (hFle _)).aestronglyMeasurable.mul
      ((hdm j).mono (hFle _)).aestronglyMeasurable) (C * C)
      (((hdC i).and (hdC j)).mono fun ω h ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul h.1 h.2 (abs_nonneg _) ((abs_nonneg _).trans h.1))
  -- off-diagonal terms vanish
  have hoff : ∀ i j, i < j → ∫ ω, d i ω * d j ω ∂P = 0 := by
    intro i j hij
    have hm : StronglyMeasurable[F j] (d i) := (hdm i).mono (hF (Nat.succ_le_of_lt hij))
    exact integral_mul_mds_real (hFle j) hm (hprod i j) (hdi j) (hmds j)
  have hsym : ∀ i j, i ≠ j → ∫ ω, d i ω * d j ω ∂P = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hoff i j h
    · rw [show (fun ω ↦ d i ω * d j ω) = fun ω ↦ d j ω * d i ω from funext fun ω ↦ mul_comm _ _]
      exact hoff j i h
  have hexp : ∀ ω, (∑ i ∈ range k, d i ω) ^ 2 =
      ∑ i ∈ range k, ∑ j ∈ range k, d i ω * d j ω := fun ω ↦ by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod i j]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hprod i j,
    Finset.sum_eq_single i (fun j _ hji ↦ hsym i j (Ne.symm hji))
      (fun h ↦ absurd hi h)]
  congr 1
  ext ω
  ring

end InferenceToolkit
