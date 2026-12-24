/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.Inference.InferenceLindeberg
public import SomeBounds.Inference.InferenceCoverage
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Multiplier bootstrap: a CLT uniform over coefficient arrays

Let `ξ = g(V)` with `V ~ ρ`, `E ξ = 0` and `E ξ² = 1` (for example
`ρ = Poisson(1)` and `g v = v - 1`, Rademacher, or Gamma multipliers). For
coefficients `u ∈ ℝᵐ` write `M_u(v) = ∑ᵢ uᵢ g(vᵢ)` on the product space
`(βᵐ, ρ^{⊗m})`.

* `multiplier_uniform`: for every `ε > 0` there is `δ > 0` such that, for every
  `m` and every `u` with `|∑ uᵢ² - 1| ≤ δ` and `maxᵢ |uᵢ| ≤ δ`, the closed and
  open CDFs of `M_u` are within `ε` of `Φ` uniformly on `ℝ`. No third moment is
  needed: this replaces a conditional Berry–Esseen bound when no rate is
  required.
* `multiplier_tracks`: the same along any filter on which the energy tends to
  one and the largest coefficient to zero. For data-dependent coefficients and
  the filter of high-probability events this is the conditional-in-probability
  limit of the multiplier bootstrap.

The proof argues by contradiction: a violating sequence of coefficient arrays
is an independent triangular array satisfying Lindeberg's condition
(`lindeberg_of_weighted`), so the Lindeberg–Feller theorem and Pólya's theorem
give uniform CDF convergence along it.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace InferenceToolkit

variable {β : Type*} [MeasurableSpace β] (ρ : Measure β) [IsProbabilityMeasure ρ] {g : β → ℝ}

/-- The squared tail of one multiplier: `τ(M) = E[ξ² ; |ξ| > M]`. -/
def sqTail (g : β → ℝ) (M : ℝ) : ℝ := ∫ y in {y | M < |g y|}, (g y) ^ 2 ∂ρ

omit [IsProbabilityMeasure ρ] in
theorem tendsto_sqTail (hg : MemLp g 2 ρ) (hgm : Measurable g) :
    Tendsto (sqTail ρ g) atTop (𝓝 0) := by
  have hint : Integrable (fun y ↦ (g y) ^ 2) ρ := hg.integrable_sq
  have hmeas : ∀ M : ℝ, MeasurableSet {y | M < |g y|} := fun M ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hgm)
  have key : Tendsto (fun M ↦ ∫ y, {y | M < |g y|}.indicator (fun y ↦ (g y) ^ 2) y ∂ρ) atTop
      (𝓝 (∫ _y, (0 : ℝ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (g y) ^ 2)
      (Eventually.of_forall fun M ↦ (hint.indicator (hmeas M)).aestronglyMeasurable)
      (Eventually.of_forall fun M ↦ ae_of_all _ fun y ↦ ?_) hint (ae_of_all _ fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) y)]
      exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) y
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |g y|] with M hM
      rw [indicator_of_notMem (by simpa [mem_ofPred_eq, not_lt] using hM)]
  simp only [integral_zero] at key
  refine key.congr fun M ↦ ?_
  rw [sqTail, integral_indicator (hmeas M)]

/-! ### One row of multiplier summands -/

section Row

variable {m : ℕ}

omit [IsProbabilityMeasure ρ] in
private theorem sqTail_eq (hgm : Measurable g) (M : ℝ) :
    sqTail ρ g M = ∫ y, {y | M < |g y|}.indicator (fun y ↦ (g y) ^ 2) y ∂ρ := by
  rw [sqTail]
  exact (integral_indicator
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hgm))).symm

theorem row_indep (hgm : Measurable g) (u : Fin m → ℝ) :
    iIndepFun (fun j (v : Fin m → β) ↦ u j * g (v j)) (Measure.pi fun _ : Fin m ↦ ρ) :=
  iIndepFun_pi (X := fun j (y : β) ↦ u j * g y) fun _ ↦ (hgm.const_mul _).aemeasurable

theorem row_memLp (hg : MemLp g 2 ρ) (u : Fin m → ℝ) (j : Fin m) :
    MemLp (fun v : Fin m → β ↦ u j * g (v j)) 2 (Measure.pi fun _ : Fin m ↦ ρ) :=
  (hg.const_mul (u j)).comp_measurePreserving (measurePreserving_eval _ j)

theorem row_mean (hgm : Measurable g) (hmean : ∫ y, g y ∂ρ = 0) (u : Fin m → ℝ)
    (j : Fin m) : ∫ v : Fin m → β, u j * g (v j) ∂(Measure.pi fun _ : Fin m ↦ ρ) = 0 := by
  have h := integral_comp_eval (μ := fun _ : Fin m ↦ ρ) (i := j)
    (f := fun y ↦ u j * g y) ((hgm.const_mul (u j)).aestronglyMeasurable)
  rw [h, integral_const_mul, hmean, mul_zero]

theorem row_variance (hg : MemLp g 2 ρ) (hgm : Measurable g)
    (hmean : ∫ y, g y ∂ρ = 0) (hvar : ∫ y, (g y) ^ 2 ∂ρ = 1) (u : Fin m → ℝ) (j : Fin m) :
    variance (fun v : Fin m → β ↦ u j * g (v j)) (Measure.pi fun _ : Fin m ↦ ρ) = (u j) ^ 2 := by
  rw [variance_eq_integral (row_memLp ρ hg u j).aemeasurable, row_mean ρ hgm hmean u j]
  have h := integral_comp_eval (μ := fun _ : Fin m ↦ ρ) (i := j)
    (f := fun y ↦ (u j * g y - 0) ^ 2)
    (((hgm.const_mul (u j)).sub_const 0).pow_const 2).aestronglyMeasurable
  rw [h]
  simp only [sub_zero, mul_pow]
  rw [integral_const_mul, hvar, mul_one]

private theorem row_tail (hgm : Measurable g) (j : Fin m) (M : ℝ) :
    ∫ v in {v : Fin m → β | M < |g (v j)|}, (g (v j)) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ ρ) ≤
      sqTail ρ g M := by
  have hmeas : MeasurableSet {y | M < |g y|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hgm)
  have hpre : {v : Fin m → β | M < |g (v j)|} = (fun v : Fin m → β ↦ v j) ⁻¹' {y | M < |g y|} :=
    rfl
  rw [hpre, ← integral_indicator ((measurable_pi_apply j) hmeas)]
  have hfun : ((fun v : Fin m → β ↦ v j) ⁻¹' {y | M < |g y|}).indicator
      (fun v : Fin m → β ↦ (g (v j)) ^ 2) =
      fun v ↦ {y | M < |g y|}.indicator (fun y ↦ (g y) ^ 2) (v j) := by
    ext v
    by_cases hv : M < |g (v j)|
    · rw [indicator_of_mem (show v ∈ _ from hv), indicator_of_mem (show v j ∈ _ from hv)]
    · rw [indicator_of_notMem (show v ∉ _ from hv), indicator_of_notMem (show v j ∉ _ from hv)]
  rw [hfun, integral_comp_eval (μ := fun _ : Fin m ↦ ρ) (i := j)
    (((hgm.pow_const 2).indicator hmeas).aestronglyMeasurable), ← sqTail_eq ρ hgm]

end Row

/-- **Uniform multiplier CLT.** -/
theorem multiplier_uniform (hg : MemLp g 2 ρ) (hgm : Measurable g)
    (hmean : ∫ y, g y ∂ρ = 0) (hvar : ∫ y, (g y) ^ 2 ∂ρ = 1) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m : ℕ) (u : Fin m → ℝ),
      |∑ i, (u i) ^ 2 - 1| ≤ δ → (∀ i, |u i| ≤ δ) → ∀ x,
        |(Measure.pi fun _ : Fin m ↦ ρ).real {v | ∑ i, u i * g (v i) ≤ x} - Φ x| ≤ ε ∧
        |(Measure.pi fun _ : Fin m ↦ ρ).real {v | ∑ i, u i * g (v i) < x} - Φ x| ≤ ε := by
  intro ε hε
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ m, ∃ u : Fin m → ℝ, |∑ i, (u i) ^ 2 - 1| ≤ 1 / (n + 1) ∧
      (∀ i, |u i| ≤ 1 / (n + 1)) ∧ ∃ x,
        ¬ (|(Measure.pi fun _ : Fin m ↦ ρ).real {v | ∑ i, u i * g (v i) ≤ x} - Φ x| ≤ ε ∧
          |(Measure.pi fun _ : Fin m ↦ ρ).real {v | ∑ i, u i * g (v i) < x} - Φ x| ≤ ε) := by
    intro n
    by_contra h
    refine hcon ⟨1 / (n + 1), by positivity, fun m u h1 h2 x ↦ ?_⟩
    by_contra h3
    exact h ⟨m, u, h1, h2, x, h3⟩
  choose m u hu1 hu2 x hx using hbad
  have henergy : Tendsto (fun n ↦ ∑ i, (u n i) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h1)
    rw [Real.norm_eq_abs]
    exact hu1 n
  have hvar' : Tendsto (fun n ↦ (∑ j, variance (fun v : Fin (m n) → β ↦ u n j * g (v j))
      (Measure.pi fun _ : Fin (m n) ↦ ρ)) / (1 : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa [row_variance ρ hg hgm hmean hvar] using henergy
  have hLind := lindeberg_of_weighted (P := fun n ↦ Measure.pi fun _ : Fin (m n) ↦ ρ)
    (Y := fun n j v ↦ g (v j)) (u := u) (s := fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦ one_pos)
    (fun n j ↦ hg.comp_measurePreserving (measurePreserving_eval _ j))
    (fun n j ↦ hgm.comp (measurable_pi_apply j)) (fun n j M ↦ row_tail ρ hgm j M)
    (tendsto_sqTail ρ hg hgm) (B := 2)
    (by
      filter_upwards [henergy.eventually (eventually_le_nhds (show (1 : ℝ) < 2 by norm_num))]
        with n hn
      simpa using hn)
    (by
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      filter_upwards [eventually_ge_atTop N] with n hn j
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith [hu2 n j])
  have hclt := IndependentArrayCLT.tendstoInDistribution_sum_div
    (P := fun n ↦ Measure.pi fun _ : Fin (m n) ↦ ρ)
    (X := fun n j v ↦ u n j * g (v j)) (s := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ one_pos)
    (fun n ↦ row_indep ρ hgm (u n)) (fun n j ↦ row_memLp ρ hg (u n) j)
    (fun n j ↦ row_mean ρ hgm hmean (u n) j) hvar' hLind
  have hclt' : TendstoInDistribution (fun n (v : Fin (m n) → β) ↦ ∑ j, u n j * g (v j)) atTop id
      (fun n ↦ Measure.pi fun _ : Fin (m n) ↦ ρ) (gaussianReal 0 1) :=
    hclt.congr (fun n ↦ ae_of_all _ fun v ↦ by simp) (ae_of_all _ fun _ ↦ rfl)
  obtain ⟨n, hn⟩ := (uniform_cdf hclt' ε hε).exists
  exact hx n (hn (x n))

/-- **Conditional multiplier limit along a filter.** If the coefficient energy
tends to one and the largest coefficient tends to zero along `L`, the closed and
open CDFs of the multiplier sum track `Φ` uniformly, eventually along `L`. -/
theorem multiplier_tracks (hg : MemLp g 2 ρ) (hgm : Measurable g)
    (hmean : ∫ y, g y ∂ρ = 0) (hvar : ∫ y, (g y) ^ 2 ∂ρ = 1)
    {W : Type*} (L : Filter W) (m : W → ℕ) (u : ∀ w, Fin (m w) → ℝ)
    (energy : Tendsto (fun w ↦ ∑ i, (u w i) ^ 2) L (𝓝 1))
    (maximum : ∀ δ > (0 : ℝ), ∀ᶠ w in L, ∀ i, |u w i| ≤ δ) :
    ∀ ε > (0 : ℝ), ∀ᶠ w in L, ∀ x,
      |(Measure.pi fun _ : Fin (m w) ↦ ρ).real {v | ∑ i, u w i * g (v i) ≤ x} - Φ x| ≤ ε ∧
      |(Measure.pi fun _ : Fin (m w) ↦ ρ).real {v | ∑ i, u w i * g (v i) < x} - Φ x| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := multiplier_uniform ρ hg hgm hmean hvar ε hε
  have he : ∀ᶠ w in L, |∑ i, (u w i) ^ 2 - 1| ≤ δ := by
    have := (Metric.tendsto_nhds.mp energy) δ hδ
    filter_upwards [this] with w hw
    rw [Real.dist_eq] at hw
    exact hw.le
  filter_upwards [he, maximum δ hδ] with w h1 h2
  exact hunif (m w) (u w) h1 h2

end InferenceToolkit
