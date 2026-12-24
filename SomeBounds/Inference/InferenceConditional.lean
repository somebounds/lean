/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.Inference.InferenceMultiplier

/-! # Conditional limits given the data: the multiplier bootstrap in probability

At sample size `n` the data live on `(Ωd n, Pd n)` and the bootstrap multipliers
on `(Ωm n, Q n)`, independently, so the joint law is `(Pd n).prod (Q n)`. A
statistic `T n : Ωd n × Ωm n → ℝ` has, at data point `ω`, the conditional
distribution function `x ↦ Q n {v | T n (ω, v) ≤ x}`.

* `CondTracks Pd Q T`: the conditional law of `T` converges to `N(0,1)` in
  probability, uniformly in the threshold.
* `conditional_markov`: an event of small joint probability has small
  conditional probability, except on a data event of small probability.
* `condTracks_of_vanishing_sub`: a remainder vanishing in *joint* probability
  does not change a conditional Gaussian limit.
* `condTracks_multiplier`: data-dependent coefficients with energy one and
  vanishing maximum in probability give a conditional Gaussian limit
  (from `multiplier_uniform`).
* `vanishing_mul_of_cond_sq`: `(ρ - 1) Z → 0` jointly when `ρ → 1` jointly and
  `Z` has conditional second moment at most one.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace InferenceToolkit

/-- An event of joint probability `p` has conditional probability at least `η`
only on a data event of probability at most `p / η`. -/
theorem conditional_markov {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η ≤ ν.real (Prod.mk ω ⁻¹' A)} ≤ (μ.prod ν).real A / η := by
  have hf : Measurable fun ω ↦ ν (Prod.mk ω ⁻¹' A) := measurable_measure_prodMk_left hA
  have hset : {ω | η ≤ ν.real (Prod.mk ω ⁻¹' A)} =
      {ω | ENNReal.ofReal η ≤ ν (Prod.mk ω ⁻¹' A)} := by
    ext ω
    simp only [mem_ofPred_eq, measureReal_def]
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  have hm := mul_meas_ge_le_lintegral₀ (μ := μ) hf.aemeasurable (ENNReal.ofReal η)
  rw [← Measure.prod_apply hA, ← hset] at hm
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le, ← measureReal_def, ← measureReal_def] at hr
  rw [le_div_iff₀ hη, mul_comm]
  exact hr

/-- Sum of two remainders vanishing in probability vanishes in probability. -/
theorem vanishes_add {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
    {X Y : (i : ι) → Ω i → ℝ} (hX : VanishesInProbability μ l X)
    (hY : VanishesInProbability μ l Y) :
    VanishesInProbability μ l (fun i ω ↦ X i ω + Y i ω) := by
  intro ε hε
  have h := (hX (ε / 2) (by positivity)).add (hY (ε / 2) (by positivity))
  rw [add_zero] at h
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) h
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon hω
  linarith [abs_add_le (X i ω) (Y i ω)]

variable {Ωd Ωm : ℕ → Type*} [∀ n, MeasurableSpace (Ωd n)] [∀ n, MeasurableSpace (Ωm n)]
  {Pd : (n : ℕ) → Measure (Ωd n)} [∀ n, IsProbabilityMeasure (Pd n)]
  {Q : (n : ℕ) → Measure (Ωm n)} [∀ n, IsProbabilityMeasure (Q n)]

/-- The conditional law of `T n (ω, ·)` given the data tracks `N(0,1)` uniformly in
the threshold, in probability over the data. -/
def CondTracks (Pd : (n : ℕ) → Measure (Ωd n)) (Q : (n : ℕ) → Measure (Ωm n))
    (T : (n : ℕ) → Ωd n × Ωm n → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto
    (fun n ↦ (Pd n).real {ω | ∃ x, ε < |(Q n).real {v | T n (ω, v) ≤ x} - Φ x|}) atTop (𝓝 0)

/-- **Conditional Slutsky.** A remainder vanishing in joint probability does not
change a conditional Gaussian limit. -/
theorem condTracks_of_vanishing_sub {X Y : (n : ℕ) → Ωd n × Ωm n → ℝ}
    (hX : CondTracks Pd Q X) (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hXY : VanishesInProbability (fun n ↦ (Pd n).prod (Q n)) atTop
      (fun n p ↦ Y n p - X n p)) :
    CondTracks Pd Q Y := by
  intro ε hε
  set t := ε / 3 with ht
  have ht0 : 0 < t := by positivity
  let A : (n : ℕ) → Set (Ωd n × Ωm n) := fun n ↦ {p | t ≤ ‖Y n p - X n p‖}
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_le measurable_const (((hYm n).sub (hXm n)).norm)
  have hC : Tendsto (fun n ↦ (Pd n).real {ω | t ≤ (Q n).real (Prod.mk ω ⁻¹' A n)}) atTop
      (𝓝 0) := by
    have h := (hXY t ht0).div_const t
    rw [zero_div] at h
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ conditional_markov (Pd n) (Q n) (hA n) ht0) h
  have hsum := (hX t ht0).add hC
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_lt, not_le] at hcon hω
  obtain ⟨hgood, hsmall⟩ := hcon
  obtain ⟨x, hx⟩ := hω
  set q := (Q n).real (Prod.mk ω ⁻¹' A n)
  have hup : (Q n).real {v | Y n (ω, v) ≤ x} ≤ (Q n).real {v | X n (ω, v) ≤ x + t} + q := by
    refine (measureReal_mono (fun v hv ↦ ?_) (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    by_cases hb : t ≤ ‖Y n (ω, v) - X n (ω, v)‖
    · exact Or.inr hb
    · left
      simp only [mem_ofPred_eq, Real.norm_eq_abs, not_le] at hv hb ⊢
      linarith [(abs_lt.mp hb).1]
  have hlo : (Q n).real {v | X n (ω, v) ≤ x - t} ≤ (Q n).real {v | Y n (ω, v) ≤ x} + q := by
    refine (measureReal_mono (fun v hv ↦ ?_) (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    by_cases hb : t ≤ ‖Y n (ω, v) - X n (ω, v)‖
    · exact Or.inr hb
    · left
      simp only [mem_ofPred_eq, Real.norm_eq_abs, not_le] at hv hb ⊢
      linarith [(abs_lt.mp hb).2]
  have g1 := abs_le.mp (hgood (x + t))
  have g2 := abs_le.mp (hgood (x - t))
  have l1 := (abs_le.mp (gaussian_cdf_lipschitz (x + t) x))
  have l2 := (abs_le.mp (gaussian_cdf_lipschitz x (x - t)))
  simp only [add_sub_cancel_left, sub_sub_cancel, abs_of_pos ht0] at l1 l2
  rcases lt_abs.mp hx with hx | hx <;> linarith [g1.1, g1.2, g2.1, g2.2, l1.1, l1.2, l2.1, l2.2]

/-- **Conditional multiplier CLT.** Data-dependent coefficients whose energy tends
to one and whose largest entry tends to zero, in probability over the data, give a
conditional Gaussian limit for the multiplier sum. -/
theorem condTracks_multiplier {β : Type*} [MeasurableSpace β] (ρ : Measure β)
    [IsProbabilityMeasure ρ] {g : β → ℝ} (hg : MemLp g 2 ρ) (hgm : Measurable g)
    (hmean : ∫ y, g y ∂ρ = 0) (hvar : ∫ y, (g y) ^ 2 ∂ρ = 1)
    {m : ℕ → ℕ} (u : (n : ℕ) → Ωd n → Fin (m n) → ℝ)
    (hu : ∀ δ > (0 : ℝ), Tendsto (fun n ↦ (Pd n).real
      {ω | ¬ (|∑ i, (u n ω i) ^ 2 - 1| ≤ δ ∧ ∀ i, |u n ω i| ≤ δ)}) atTop (𝓝 0)) :
    CondTracks Pd (fun n ↦ Measure.pi fun _ : Fin (m n) ↦ ρ)
      (fun n p ↦ ∑ i, u n p.1 i * g (p.2 i)) := by
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := multiplier_uniform ρ hg hgm hmean hvar ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hu δ hδ)
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  simp only [mem_ofPred_eq] at hω ⊢
  intro hgood
  obtain ⟨x, hx⟩ := hω
  exact absurd (hunif _ (u n ω) hgood.1 hgood.2 x).1 (not_le.mpr hx)

/-- **Ratio step.** If `ρ → 1` in joint probability and `Z` has conditional second
moment at most one at every data point, then `(ρ - 1) Z → 0` in joint probability. -/
theorem vanishing_mul_of_cond_sq {R Z : (n : ℕ) → Ωd n × Ωm n → ℝ}
    (hZm : ∀ n, Measurable (Z n))
    (hZ2 : ∀ n ω, Integrable (fun v ↦ (Z n (ω, v)) ^ 2) (Q n))
    (hZ1 : ∀ n ω, ∫ v, (Z n (ω, v)) ^ 2 ∂Q n ≤ 1)
    (hR : VanishesInProbability (fun n ↦ (Pd n).prod (Q n)) atTop (fun n p ↦ R n p - 1)) :
    VanishesInProbability (fun n ↦ (Pd n).prod (Q n)) atTop
      (fun n p ↦ (R n p - 1) * Z n p) := by
  intro t ht
  rw [Metric.tendsto_nhds]
  intro η hη
  -- choose `K` with `1/K² < η/2`
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / η + 1)
  have hK1 : (1 : ℝ) ≤ K := by
    have : (0 : ℝ) ≤ 2 / η := by positivity
    linarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hKη : 1 / (K : ℝ) ^ 2 < η / 2 := by
    have h1 : 1 / (K : ℝ) ^ 2 ≤ 1 / K := by
      rw [div_le_div_iff₀ (by positivity) hKpos]; nlinarith
    have h2 : 1 / (K : ℝ) < η / 2 := by
      rw [div_lt_iff₀ hKpos]
      have := (div_lt_iff₀ hη).mp (show 2 / η < K by linarith)
      nlinarith
    linarith
  -- the joint probability that `|Z| ≥ K` is at most `1/K²`
  have hZtail : ∀ n, ((Pd n).prod (Q n)).real {p | (K : ℝ) ≤ ‖Z n p‖} ≤ 1 / (K : ℝ) ^ 2 := by
    intro n
    have hAm : MeasurableSet {p : Ωd n × Ωm n | (K : ℝ) ≤ ‖Z n p‖} :=
      measurableSet_le measurable_const (hZm n).norm
    have hslice : ∀ ω, (Q n) (Prod.mk ω ⁻¹' {p | (K : ℝ) ≤ ‖Z n p‖}) ≤
        ENNReal.ofReal (1 / (K : ℝ) ^ 2) := by
      intro ω
      have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun v ↦ sq_nonneg (Z n (ω, v)))
        (hZ2 n ω) ((K : ℝ) ^ 2)
      have hset : Prod.mk ω ⁻¹' {p | (K : ℝ) ≤ ‖Z n p‖} = {v | (K : ℝ) ^ 2 ≤ (Z n (ω, v)) ^ 2} := by
        ext v
        simp only [mem_preimage, mem_ofPred_eq, Real.norm_eq_abs]
        rw [← sq_abs (Z n (ω, v))]
        exact (sq_le_sq₀ hKpos.le (abs_nonneg _)).symm
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hm.trans (hZ1 n ω)
    rw [measureReal_def]
    have hJ : ((Pd n).prod (Q n)) {p | (K : ℝ) ≤ ‖Z n p‖} ≤ ENNReal.ofReal (1 / (K : ℝ) ^ 2) := by
      rw [Measure.prod_apply hAm]
      calc ∫⁻ ω, (Q n) (Prod.mk ω ⁻¹' {p | (K : ℝ) ≤ ‖Z n p‖}) ∂Pd n
          ≤ ∫⁻ _ω, ENNReal.ofReal (1 / (K : ℝ) ^ 2) ∂Pd n := lintegral_mono hslice
        _ = ENNReal.ofReal (1 / (K : ℝ) ^ 2) := by simp
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hRt := (Metric.tendsto_nhds.mp (hR (t / K) (by positivity))) (η / 2) (by positivity)
  filter_upwards [hRt] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn ⊢
  calc ((Pd n).prod (Q n)).real {p | t ≤ ‖(R n p - 1) * Z n p‖}
      ≤ ((Pd n).prod (Q n)).real ({p | t / K ≤ ‖R n p - 1‖} ∪ {p | (K : ℝ) ≤ ‖Z n p‖}) := by
        refine measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _)
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs, abs_mul] at hcon hp
        have : |R n p - 1| * |Z n p| < t / K * K :=
          mul_lt_mul'' hcon.1 hcon.2 (abs_nonneg _) (abs_nonneg _)
        rw [div_mul_cancel₀ _ hKpos.ne'] at this
        linarith
    _ ≤ _ := measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hn ((hZtail n).trans hKη.le)
    _ = η := add_halves η

end InferenceToolkit
