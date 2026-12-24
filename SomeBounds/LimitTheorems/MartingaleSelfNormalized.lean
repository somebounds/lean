/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.MartingaleCLT
public import SomeBounds.Inference.InferenceVariance

/-! # Self-normalized martingale limits

Under the hypotheses of `hall_heyde`, with `Aₙ = ∑ᵢ xᵢ`, the canonical
normalizers `Bₙ² = ∑ᵢ E[xᵢ² | F i]` (conditional variance) and `Bₙ² = ∑ᵢ xᵢ²`
(quadratic variation) both give `Aₙ / Bₙ →d N(0,1)`. This is the asymptotic
form of the self-normalized martingale CLT for the canonical pair `(Aₙ, Bₙ)` of
de la Peña, Lai and Shao, *Self-Normalized Processes* (2009), Chapter 15.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace InferenceToolkit

variable {Ωr : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ωr n)]
  {P : (n : ℕ) → Measure (Ωr n)} [∀ n, IsProbabilityMeasure (P n)]

/-- **Self-normalized martingale CLT.** -/
theorem hall_heyde_selfNormalized (F : (n : ℕ) → ℕ → MeasurableSpace (Ωr n))
    (hF : ∀ n, Monotone (F n)) (hFle : ∀ n j, F n j ≤ mΩ n) (k : ℕ → ℕ)
    (x : (n : ℕ) → ℕ → Ωr n → ℝ) (hxm : ∀ n i, StronglyMeasurable[F n (i + 1)] (x n i))
    (hx2 : ∀ n i, MemLp (x n i) 2 (P n)) (hmds : ∀ n i, (P n)[x n i | F n i] =ᵐ[P n] 0)
    (hV : VanishesInProbability P atTop
      (fun n ω ↦ ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω - 1))
    (hL : ∀ ε > (0 : ℝ), VanishesInProbability P atTop
      (fun n ω ↦ ∑ i ∈ range (k n), ((P n)[fun ω ↦ largeSq ε (x n i ω) | F n i]) ω)) :
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ range (k n), x n i ω) /
        Real.sqrt (∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω)) atTop id P
        (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n ω ↦ (∑ i ∈ range (k n), x n i ω) /
        Real.sqrt (∑ i ∈ range (k n), (x n i ω) ^ 2)) atTop id P (gaussianReal 0 1) := by
  obtain ⟨hclt, hqv⟩ := hall_heyde F hF hFle k x hxm hx2 hmds hV hL
  have hxmeas : ∀ n i, Measurable (x n i) := fun n i ↦ ((hxm n i).mono (hFle n _)).measurable
  have hA : ∀ n, AEMeasurable (fun ω ↦ ∑ i ∈ range (k n), x n i ω) (P n) := fun n ↦
    (Finset.measurable_fun_sum _ fun i _ ↦ hxmeas n i).aemeasurable
  have hA1 : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range (k n), x n i ω) / (1 : ℝ)) atTop id P
      (gaussianReal 0 1) := by simpa using hclt
  have hVm : ∀ n, Measurable fun ω ↦ ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω :=
    fun n ↦ Finset.measurable_fun_sum _ fun i _ ↦
      (stronglyMeasurable_condExp.mono (hFle n i)).measurable
  have hQm : ∀ n, Measurable fun ω ↦ ∑ i ∈ range (k n), (x n i ω) ^ 2 := fun n ↦
    Finset.measurable_fun_sum _ fun i _ ↦ (hxmeas n i).pow_const 2
  have hratio : ∀ {B : (n : ℕ) → Ωr n → ℝ}, VanishesInProbability P atTop (fun n ω ↦ B n ω - 1) →
      VanishesInProbability P atTop (fun n ω ↦ Real.sqrt (B n ω) / (1 : ℝ) - 1) := by
    intro B hB
    have h := vanishes_sqrt_ratio (P := P) one_pos hB
    simpa [Real.sqrt_one] using h
  refine ⟨div_of_ratio (s := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ one_ne_zero) hA1
    (hratio hV) hA (fun n ↦ (hVm n).sqrt.aemeasurable), ?_⟩
  have hQ : VanishesInProbability P atTop (fun n ω ↦ ∑ i ∈ range (k n), (x n i ω) ^ 2 - 1) := by
    have h := vanishes_add₂ hqv hV
    have heq : (fun n ω ↦ ∑ i ∈ range (k n), (x n i ω) ^ 2 - 1) = fun n ω ↦
        (∑ i ∈ range (k n), (x n i ω) ^ 2 -
          ∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω) +
        (∑ i ∈ range (k n), ((P n)[fun ω ↦ (x n i ω) ^ 2 | F n i]) ω - 1) := by
      funext n ω; ring
    rw [heq]; exact h
  exact div_of_ratio (s := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ one_ne_zero) hA1
    (hratio hQ) hA (fun n ↦ (hQm n).sqrt.aemeasurable)

end InferenceToolkit
