/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0. See licenses/Mathlib-LICENSE.
Authors: Rémy Degenne
Adapted the fixed-space Slutsky proof to row-dependent spaces.
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean#L191
-/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.

The proof of `tendstoInDistribution_of_vanishing_sub` follows Mathlib's
`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`
(Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean at fc4f59e5),
with the single probability space replaced by one space per row.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Slutsky's theorem for rows on varying probability spaces

Mathlib states Slutsky's theorem for sequences on one common probability space.
In triangular-array limit theorems each row `i` lives on its own space `Ω i`
with probability `μ i`. Convergence in probability then has to be stated row by
row, as `VanishesInProbability`. This file proves:

* `tendstoInDistribution_of_vanishing_sub`: if `X i →d Z` and `Y i - X i → 0`
  in probability, then `Y i →d Z`;
* `TendstoInDistribution.prodMk_of_vanishing`: if moreover `W i → c` in
  probability, then `(X i, W i) →d (Z, c)`; and its continuous-mapping form;
* the real-valued corollaries used for inference: an additive remainder, a
  multiplicative ratio tending to one, and the self-normalized form
  `A i / B i →d Z` when `A i / s i →d Z` and `B i / s i → 1` in probability
  (the "canonical pair" shape of de la Peña, Lai and Shao,
  *Self-Normalized Processes*, 2009, §1.1).
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace InferenceToolkit

variable {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {l : Filter ι}

/-- Row-wise convergence in probability to zero: for every `ε > 0` the row
probability that `‖Y i‖ ≥ ε` tends to zero along `l`. -/
def VanishesInProbability [Norm E] (μ : (i : ι) → Measure (Ω i)) (l : Filter ι)
    (Y : (i : ι) → Ω i → E) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun i ↦ (μ i).real {ω | ε ≤ ‖Y i ω‖}) l (𝓝 0)

section General

variable [SeminormedAddCommGroup E] {mE : MeasurableSpace E} [BorelSpace E]
  [SecondCountableTopology E]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Slutsky, additive form, varying row spaces.** If `X i` converges in
distribution to `Z` and `Y i - X i` vanishes in probability row by row, then `Y i`
converges in distribution to `Z`. -/
theorem tendstoInDistribution_of_vanishing_sub [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → E} (Y : (i : ι) → Ω i → E) {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z μ μ')
    (hXY : VanishesInProbability μ l (fun i ω ↦ Y i ω - X i ω))
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) :
    TendstoInDistribution Y l Z μ μ' := by
  have hZ : AEMeasurable Z μ' := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) (μ i) := hXZ.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  refine ⟨hY, hZ, ?_⟩
  suffices ∀ (F : E → ℝ) (hF_bounded : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (hF_lip : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂((μ n).map (Y n))) l (𝓝 (∫ ω, F ω ∂(μ'.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]
    simpa using! tendsto_const_nhds
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in l,
      |∫ ω, F ω ∂((μ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    convert! this (ε / L) (by positivity)
    field_simp
  intro ε hε
  have h_le n : |∫ ω, F ω ∂((μ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)|
      ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)| := by
    refine (abs_sub_le (∫ ω, F ω ∂((μ n).map (Y n))) (∫ ω, F ω ∂((μ n).map (X n)))
      (∫ ω, F ω ∂(μ'.map Z))).trans ?_
    gcongr
    have hYn := hY n
    have hXn := hX n
    have h_int_Y : Integrable (fun x ↦ F (Y n x)) (μ n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (Y n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
    have h_int_X : Integrable (fun x ↦ F (X n x)) (μ n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (X n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
    have h_int_sub : Integrable (fun a ↦ ‖F (Y n a) - F (X n a)‖) (μ n) := by
      rw [integrable_norm_iff (by fun_prop)]
      exact h_int_Y.sub h_int_X
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc ‖∫ a, F (Y n a) - F (X n a) ∂(μ n)‖
    _ ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂(μ n) := norm_integral_le_integral_norm _
    _ = ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, ‖F (Y n a) - F (X n a)‖ ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, ‖F (Y n a) - F (X n a)‖ ∂(μ n) := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ h_int_sub
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    _ ≤ ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, L * (ε / 2) ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, M ∂(μ n) := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun x hx ↦ hF_lip.norm_sub_le_of_le hx.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
        rw [← dist_eq_norm]
        convert hF_bounded _ _
    _ = L * (ε / 2) * (μ n).real {x | ‖Y n x - X n x‖ < ε / 2}
        + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      rw [mul_assoc]
      gcongr
      grw [measureReal_le_one, mul_one]
  have h_tendsto :
      Tendsto (fun n ↦ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) l (𝓝 (L * ε / 2)) := by
    suffices Tendsto (fun n ↦ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) l
        (𝓝 (L * ε / 2 + M * 0 + 0)) by
      simpa
    refine (Tendsto.add ?_ (Tendsto.const_mul _ ?_)).add ?_
    · rw [mul_div_assoc]
      exact tendsto_const_nhds
    · exact hXY (ε / 2) (by positivity)
    · replace hXZ := hXZ.tendsto
      simp_rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hXZ
      simpa [tendsto_iff_dist_tendsto_zero] using! hXZ F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn using (h_le n).trans_lt hn

/-- **Slutsky's theorem, varying row spaces.** If `X i →d Z` and `W i → c` in
probability row by row, then `(X i, W i) →d (Z, c)`. -/
theorem prodMk_of_vanishing [l.IsCountablyGenerated]
    {E' : Type*} {mE' : MeasurableSpace E'} [SeminormedAddCommGroup E']
    [SecondCountableTopology E'] [BorelSpace E']
    {X : (i : ι) → Ω i → E} {W : (i : ι) → Ω i → E'} {Z : Ω' → E} {c : E'}
    (hXZ : TendstoInDistribution X l Z μ μ')
    (hW : VanishesInProbability μ l (fun i ω ↦ W i ω - c))
    (hW_meas : ∀ i, AEMeasurable (W i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ (X i ω, W i ω)) l (fun ω ↦ (Z ω, c)) μ μ' := by
  have hX : ∀ i, AEMeasurable (X i) (μ i) := hXZ.forall_aemeasurable
  refine tendstoInDistribution_of_vanishing_sub (X := fun i ω ↦ (X i ω, c))
    (fun i ω ↦ (X i ω, W i ω)) ?_ ?_ (fun i ↦ (hX i).prodMk (hW_meas i))
  · exact hXZ.continuous_comp (g := fun x ↦ (x, c)) (by fun_prop)
  · intro ε hε
    refine (hW ε hε).congr fun i ↦ ?_
    congr 1
    ext ω
    simp [Prod.norm_def]

/-- Continuous-mapping form of `prodMk_of_vanishing`. -/
theorem continuous_comp_prodMk_of_vanishing [l.IsCountablyGenerated]
    {E' F : Type*} {mE' : MeasurableSpace E'} [SeminormedAddCommGroup E']
    [SecondCountableTopology E'] [BorelSpace E']
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] {g : E × E' → F} (hg : Continuous g)
    {X : (i : ι) → Ω i → E} {W : (i : ι) → Ω i → E'} {Z : Ω' → E} {c : E'}
    (hXZ : TendstoInDistribution X l Z μ μ')
    (hW : VanishesInProbability μ l (fun i ω ↦ W i ω - c))
    (hW_meas : ∀ i, AEMeasurable (W i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ g (X i ω, W i ω)) l (fun ω ↦ g (Z ω, c)) μ μ' :=
  (prodMk_of_vanishing hXZ hW hW_meas).continuous_comp hg

end General

/-! ## Real-valued corollaries -/

section Real

variable {X Y R A B : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}

/-- A remainder vanishing in probability does not change the limit law. -/
theorem add_vanishing [l.IsCountablyGenerated]
    (hXZ : TendstoInDistribution X l Z μ μ')
    (hR : VanishesInProbability μ l R) (hR_meas : ∀ i, AEMeasurable (R i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ X i ω + R i ω) l Z μ μ' :=
  tendstoInDistribution_of_vanishing_sub _ hXZ
    (fun ε hε ↦ (hR ε hε).congr fun i ↦ by simp)
    (fun i ↦ (hXZ.forall_aemeasurable i).add (hR_meas i))

/-- A multiplicative ratio tending to one in probability does not change the
limit law. -/
theorem mul_vanishing [l.IsCountablyGenerated]
    (hXZ : TendstoInDistribution X l Z μ μ')
    (hR : VanishesInProbability μ l (fun i ω ↦ R i ω - 1))
    (hR_meas : ∀ i, AEMeasurable (R i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ R i ω * X i ω) l Z μ μ' := by
  have h := continuous_comp_prodMk_of_vanishing (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
    (by fun_prop) hXZ hR hR_meas
  simpa using h

/-- If `R i → 1` in probability, so does `(R i)⁻¹` (with Lean's `0⁻¹ = 0`). -/
theorem vanishesInProbability_inv_sub_one
    (hR : VanishesInProbability μ l (fun i ω ↦ R i ω - 1)) :
    VanishesInProbability μ l (fun i ω ↦ (R i ω)⁻¹ - 1) := by
  intro ε hε
  -- On `|R - 1| < δ` with `δ = min (1/2) (ε/2)` we have `|R⁻¹ - 1| < ε`.
  set δ := min (1 / 2 : ℝ) (ε / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) (hR δ hδ0)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hδh : δ ≤ 1 / 2 := min_le_left _ _
  have hδe : δ ≤ ε / 2 := min_le_right _ _
  have hR' := abs_lt.mp hlt
  have hpos : (1 : ℝ) / 2 < R i ω := by linarith
  have hRpos : 0 < R i ω := by linarith
  have key : (R i ω)⁻¹ - 1 = -(R i ω - 1) / R i ω := by field_simp; ring
  rw [key, abs_div, abs_neg, abs_of_pos hRpos] at hω
  have : |R i ω - 1| / R i ω < ε := by
    rw [div_lt_iff₀ hRpos]
    calc |R i ω - 1| < δ := hlt
      _ ≤ ε / 2 := hδe
      _ < ε * R i ω := by nlinarith
  linarith

/-- **Studentization / self-normalization.** If `A i / s i →d Z` and the
normalizer satisfies `B i / s i → 1` in probability, then `A i / B i →d Z`.
This is the asymptotic counterpart of the canonical-pair normalization of
de la Peña, Lai and Shao, *Self-Normalized Processes* (2009), §1.1 and Ch. 15. -/
theorem div_of_ratio [l.IsCountablyGenerated] {s : ι → ℝ}
    (hs : ∀ᶠ i in l, s i ≠ 0)
    (hA : TendstoInDistribution (fun i ω ↦ A i ω / s i) l Z μ μ')
    (hB : VanishesInProbability μ l (fun i ω ↦ B i ω / s i - 1))
    (hA_num : ∀ i, AEMeasurable (A i) (μ i)) (hB_meas : ∀ i, AEMeasurable (B i) (μ i)) :
    TendstoInDistribution (fun i ω ↦ A i ω / B i ω) l Z μ μ' := by
  have hinv := vanishesInProbability_inv_sub_one hB
  have h := mul_vanishing hA hinv (fun i ↦ ((hB_meas i).div_const (s i)).inv)
  -- Eventually in `i`, `(B/s)⁻¹ * (A/s) = A/B` pointwise.
  refine tendstoInDistribution_of_vanishing_sub _ h ?_ ?_
  · intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs] with i hi
    have : {ω | ε ≤ ‖A i ω / B i ω - (B i ω / s i)⁻¹ * (A i ω / s i)‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have : A i ω / B i ω - (B i ω / s i)⁻¹ * (A i ω / s i) = 0 := by
        rw [inv_div, div_mul_div_comm, mul_comm (s i), mul_div_mul_right _ _ hi, sub_self]
      rw [this, norm_zero]
      exact hε
    rw [this]
    simp
  · exact fun i ↦ (hA_num i).div (hB_meas i)

end Real

end InferenceToolkit
