/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.IndependentArrayCLT

/-! # Sufficient conditions for the Lindeberg condition

All statements concern the truncated variance sum
`IndependentArrayCLT.lindebergSum μ X s ε = s⁻² ∑ⱼ ∫_{|Xⱼ| > εs} Xⱼ²`
of a triangular array whose rows live on varying probability spaces.

* `lindeberg_of_weighted`: weighted arrays `Xₙⱼ = uₙⱼ Yₙⱼ` whose squares
  `Yₙⱼ²` are uniformly integrable (a common tail bound `τ(M) → 0`), whose
  normalized weight energy is bounded and whose largest weight is `o(sₙ)`.
  This covers fixed-law multipliers (bootstrap weights), i.i.d. rows with
  `uₙⱼ = n^{-1/2}`, and weighted sums with infinitesimal weights.
* `lindeberg_of_bounded`: summands bounded by `cₙ = o(sₙ)`.
* `lindeberg_of_lyapunov`: Lyapunov's condition with exponent `p > 2`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace InferenceToolkit

open IndependentArrayCLT

variable {Ωr : ℕ → Type*} [∀ n, MeasurableSpace (Ωr n)]
  {P : (n : ℕ) → Measure (Ωr n)} [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ}

theorem lindebergSum_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (X : Fin m → Ω → ℝ) (s ε : ℝ) : 0 ≤ lindebergSum μ X s ε := by
  unfold lindebergSum
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun ω ↦ sq_nonneg _)

/-- One weighted term: `∫_{|uY| > εs} (uY)² ≤ u² ∫_{|Y| > ε/δ} Y²` when `|u| ≤ δ s`. -/
private theorem weighted_term_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (hYm : Measurable Y)
    {u s ε δ : ℝ} (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ) (hu : |u| ≤ δ * s) :
    ∫ ω in {ω | ε * s < |u * Y ω|}, (u * Y ω) ^ 2 ∂μ ≤
      u ^ 2 * ∫ ω in {ω | ε / δ < |Y ω|}, (Y ω) ^ 2 ∂μ := by
  have hA : MeasurableSet {ω | ε * s < |u * Y ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hYm.const_mul u))
  have hB : MeasurableSet {ω | ε / δ < |Y ω|} := measurableSet_lt measurable_const (continuous_abs.measurable.comp hYm)
  have hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ := hY.integrable_sq
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_) ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
  · exact ((hY2.indicator hB)).const_mul _
  · by_cases hω : ω ∈ {ω | ε * s < |u * Y ω|}
    · have h1 : ε * s < |u| * |Y ω| := by simpa [abs_mul] using hω
      have hu0 : 0 < |u| := by
        by_contra h0
        have : |u| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg u)
        rw [this, zero_mul] at h1
        nlinarith
      have hω' : ω ∈ {ω | ε / δ < |Y ω|} := by
        change ε / δ < |Y ω|
        rw [div_lt_iff₀ hδ]
        have : ε * s < δ * s * |Y ω| :=
          lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
        nlinarith
      rw [indicator_of_mem hω]
      show _ ≤ u ^ 2 * {ω | ε / δ < |Y ω|}.indicator (fun ω ↦ (Y ω) ^ 2) ω
      rw [indicator_of_mem hω']
      exact le_of_eq (by ring)
    · rw [indicator_of_notMem hω]
      show 0 ≤ u ^ 2 * {ω | ε / δ < |Y ω|}.indicator (fun ω ↦ (Y ω) ^ 2) ω
      exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)

/-- **Lindeberg for weighted arrays with uniformly integrable squares.**
Let `Xₙⱼ = uₙⱼ Yₙⱼ`. Suppose the squared tails are dominated uniformly,
`∫_{|Yₙⱼ| > M} Yₙⱼ² ≤ τ(M)` with `τ(M) → 0`; the normalized weight energy
`∑ⱼ uₙⱼ²/sₙ²` is eventually bounded; and the weights are infinitesimal,
`maxⱼ |uₙⱼ| = o(sₙ)`. Then the Lindeberg condition holds. -/
theorem lindeberg_of_weighted {Y : (n : ℕ) → Fin (k n) → Ωr n → ℝ}
    {u : (n : ℕ) → Fin (k n) → ℝ} {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n)
    (hY : ∀ n j, MemLp (Y n j) 2 (P n)) (hYm : ∀ n j, Measurable (Y n j))
    {τ : ℝ → ℝ} (hτ : ∀ n j M, ∫ ω in {ω | M < |Y n j ω|}, (Y n j ω) ^ 2 ∂P n ≤ τ M)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    {B : ℝ} (energy : ∀ᶠ n in atTop, ∑ j, (u n j) ^ 2 / (s n) ^ 2 ≤ B)
    (small : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, |u n j| ≤ δ * s n) :
    ∀ ε > (0 : ℝ), Tendsto (fun n ↦ lindebergSum (P n) (fun j ω ↦ u n j * Y n j ω) (s n) ε)
      atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  set B' := max B 1 with hB'
  have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hτ0) (η / (2 * B')) (by positivity))
  set δ := ε / (|M₀| + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hεδ : ε / δ = |M₀| + 1 := by rw [hδ]; field_simp
  have hτb : |τ (ε / δ)| < η / (2 * B') := by
    have := hM₀ (ε / δ) (by rw [hεδ]; linarith [le_abs_self M₀])
    simpa [Real.dist_eq] using this
  filter_upwards [hs, energy, small δ hδ0] with n hsn hen hsm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lindebergSum_nonneg _ _ _ _)]
  have hterm : ∀ j, ∫ ω in {ω | ε * s n < |u n j * Y n j ω|}, (u n j * Y n j ω) ^ 2 ∂P n ≤
      (u n j) ^ 2 * τ (ε / δ) := fun j ↦
    (weighted_term_le (P n) (hY n j) (hYm n j) hsn hε hδ0 (hsm j)).trans
      (mul_le_mul_of_nonneg_left (hτ n j _) (sq_nonneg _))
  unfold lindebergSum
  calc 1 / s n ^ 2 * ∑ j, ∫ ω in {ω | ε * s n < |u n j * Y n j ω|}, (u n j * Y n j ω) ^ 2 ∂P n
      ≤ 1 / s n ^ 2 * ∑ j, (u n j) ^ 2 * τ (ε / δ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
    _ = (∑ j, (u n j) ^ 2 / (s n) ^ 2) * τ (ε / δ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ ≤ (∑ j, (u n j) ^ 2 / (s n) ^ 2) * |τ (ε / δ)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _)
          (Finset.sum_nonneg fun j _ ↦ by positivity)
    _ ≤ B' * (η / (2 * B')) := by
        refine mul_le_mul (hen.trans (le_max_left _ _)) hτb.le (abs_nonneg _) hB'pos.le
    _ < η := by
        rw [show B' * (η / (2 * B')) = η / 2 by field_simp]
        linarith

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- **Lindeberg for bounded summands.** If `|Xₙⱼ| ≤ cₙ` with `cₙ = o(sₙ)`, the
Lindeberg sum vanishes eventually. -/
theorem lindeberg_of_bounded {X : (n : ℕ) → Fin (k n) → Ωr n → ℝ} {s c : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, 0 < s n) (hX : ∀ n j ω, |X n j ω| ≤ c n)
    (hc : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, c n ≤ δ * s n) :
    ∀ ε > (0 : ℝ), Tendsto (fun n ↦ lindebergSum (P n) (X n) (s n) ε) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs, hc (ε / 2) (by positivity)] with n hsn hcn
  unfold lindebergSum
  have hempty : ∀ j, {ω | ε * s n < |X n j ω|} = ∅ := fun j ↦ by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have := hX n j ω
    nlinarith
  simp [hempty]

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- **Lyapunov's condition implies Lindeberg's.** For an exponent `p > 2`, if
`∑ⱼ E|Xₙⱼ|ᵖ / sₙᵖ → 0` then the Lindeberg condition holds. -/
theorem lindeberg_of_lyapunov {X : (n : ℕ) → Fin (k n) → Ωr n → ℝ} {s : ℕ → ℝ} {p : ℝ}
    (hp : 2 < p) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hXm : ∀ n j, Measurable (X n j))
    (hXp : ∀ n j, Integrable (fun ω ↦ |X n j ω| ^ p) (P n))
    (hL : Tendsto (fun n ↦ (∑ j, ∫ ω, |X n j ω| ^ p ∂P n) / (s n) ^ p) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun n ↦ lindebergSum (P n) (X n) (s n) ε) atTop (𝓝 0) := by
  intro ε hε
  have hq : 0 < p - 2 := by linarith
  have hbound : ∀ᶠ n in atTop, lindebergSum (P n) (X n) (s n) ε ≤
      (ε ^ (p - 2))⁻¹ * ((∑ j, ∫ ω, |X n j ω| ^ p ∂P n) / (s n) ^ p) := by
    filter_upwards [hs] with n hsn
    have hes : 0 < ε * s n := mul_pos hε hsn
    have hterm : ∀ j, ∫ ω in {ω | ε * s n < |X n j ω|}, (X n j ω) ^ 2 ∂P n ≤
        ((ε * s n) ^ (p - 2))⁻¹ * ∫ ω, |X n j ω| ^ p ∂P n := by
      intro j
      have hA : MeasurableSet {ω | ε * s n < |X n j ω|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (hXm n j))
      rw [← integral_indicator hA, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_) ((hXp n j).const_mul _)
        (ae_of_all _ fun ω ↦ ?_)
      · exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
      · by_cases hω : ω ∈ {ω | ε * s n < |X n j ω|}
        · rw [indicator_of_mem hω]
          have hlt : ε * s n < |X n j ω| := hω
          have hpos : 0 < |X n j ω| := hes.trans hlt
          have hsplit : |X n j ω| ^ p = |X n j ω| ^ (2 : ℝ) * |X n j ω| ^ (p - 2) := by
            rw [← Real.rpow_add hpos]; ring_nf
          have hmono : (ε * s n) ^ (p - 2) ≤ |X n j ω| ^ (p - 2) :=
            Real.rpow_le_rpow hes.le hlt.le hq.le
          have hpow : (0 : ℝ) < (ε * s n) ^ (p - 2) := Real.rpow_pos_of_pos hes _
          show (X n j ω) ^ 2 ≤ ((ε * s n) ^ (p - 2))⁻¹ * |X n j ω| ^ p
          rw [hsplit, Real.rpow_two, sq_abs, inv_mul_eq_div, le_div_iff₀ hpow]
          exact mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
        · rw [indicator_of_notMem hω]
          show 0 ≤ ((ε * s n) ^ (p - 2))⁻¹ * |X n j ω| ^ p
          positivity
    unfold lindebergSum
    calc 1 / s n ^ 2 * ∑ j, ∫ ω in {ω | ε * s n < |X n j ω|}, (X n j ω) ^ 2 ∂P n
        ≤ 1 / s n ^ 2 * ∑ j, ((ε * s n) ^ (p - 2))⁻¹ * ∫ ω, |X n j ω| ^ p ∂P n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
      _ = (ε ^ (p - 2))⁻¹ * ((∑ j, ∫ ω, |X n j ω| ^ p ∂P n) / (s n) ^ p) := by
          rw [← Finset.mul_sum, Real.mul_rpow hε.le hsn.le]
          have h2 : (s n) ^ p = (s n) ^ (2 : ℕ) * (s n) ^ (p - 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hsn]; norm_num
          rw [h2]
          have : 0 < (s n) ^ (p - 2) := Real.rpow_pos_of_pos hsn _
          have : 0 < ε ^ (p - 2) := Real.rpow_pos_of_pos hε _
          field_simp
  have hlim : Tendsto (fun n ↦ (ε ^ (p - 2))⁻¹ * ((∑ j, ∫ ω, |X n j ω| ^ p ∂P n) / (s n) ^ p))
      atTop (𝓝 0) := by simpa using hL.const_mul (ε ^ (p - 2))⁻¹
  exact squeeze_zero' (Eventually.of_forall fun n ↦ lindebergSum_nonneg _ _ _ _) hbound hlim

end InferenceToolkit
