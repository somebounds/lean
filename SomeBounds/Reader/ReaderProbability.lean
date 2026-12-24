/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import SomeBounds.Inference.InferenceConditional
public import SomeBounds.Inference.InferenceCoverage
public import SomeBounds.Inference.InferenceSlutsky

/-! # Standard Mathlib probability `scoped notation`, weak convergence of random measures, and bridges

Follows the `Mathlib.Probability.Notation` pattern (`P[X]`, `𝔼[X | m]`, `Var[X; μ]`, `Po(r)`):
thin 1-line `scoped notation` aliases over standard Mathlib primitives (`Measure.map`,
`ProbabilityTheory.condDistrib`, `ProbabilityTheory.gaussianReal`, `MeasureTheory.levyProkhorovDist`,
`MeasureTheory.eLpNorm`), with zero custom distribution wrapper types and zero context-specific
names (`Sample`, `Draw`, `data`, `resample`) on generic probability definitions:

* `ℒ[μ] Y` ≡ `μ.map Y` (`Measure.map Y μ : Measure E`).
* `ℒ[μ](Y | W)` ≡ `fun ω => condDistrib Y W μ (W ω)` (`Ω → Measure E`, regular conditional
  distribution as a random measure for *any* conditioning variable `W`).
* `𝒩(m, v)` ≡ `gaussianReal m v.toNNReal : Measure ℝ` and `Φ` ≡ `cdf (gaussianReal 0 1)`.
* `μ ⇝ ν` (`MeasureWeaklyTo`): `Tendsto (fun n => levyProkhorovDist (μ n) ν) atTop (𝓝 0)` — weak
  convergence of any sequence of measures `μ : ℕ → Measure E` to `ν : Measure E`.
* `M ⇝[Pr] ν` (`RandomMeasureWeaklyTo`): `∀ ε > 0, (Pr n).real {ω | ε ≤ levyProkhorovDist (M n ω) ν} → 0`
  — weak convergence in probability of any sequence of random measures `M : ∀ n, Ω n → Measure E`.
* `u ⟶ c` (`SeqTendsto`): `Tendsto u atTop (𝓝 c)`.
* `X ⟶[Pr] Y` (`ConvergesInProb`) means the distance between `X n` and `Y n` tends
  to zero in probability under `Pr n`. The sample space can vary with `n`.
* `q[a] μ` (`measureQuantile`): `sInf {t : ℝ | a ≤ cdf μ t}`.
* `‖g‖_[q, μ]` ≡ `eLpNorm g (ENNReal.ofReal q) μ : ℝ≥0∞`.
* `R =oₚ[Pr] r` (`SmallOp`) and `R =Oₚ[Pr] r` (`BigOp`).
* `a ≲ₗ b` (`PolyLogBigO`) is the usual big O up to a fixed power of `log n`.

Proves the one-time bridges connecting these directly to Mathlib's `ProbabilityMeasure`,
`TendstoInDistribution`, `HasCondDistrib` / disintegration uniqueness on product spaces, and
uniform CDF convergence (`InferenceToolkit.CondTracks`) on `ℝ`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace ReaderProbability

/-! ## 1. Laws, regular conditional laws, Gaussians, and quantiles -/

/-- Regular conditional distribution of `Y : Ω → E` given `W : Ω → β` under `μ : Measure Ω`,
viewed as a random measure `Ω → Measure E` via Mathlib's `ProbabilityTheory.condDistrib`. -/
abbrev condLaw {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → E) (W : Ω → β) : Ω → Measure E :=
  fun ω => ProbabilityTheory.condDistrib Y W μ (W ω)

/-- `ℒ[μ](Y | W)` is the regular conditional distribution `ω ↦ condDistrib Y W μ (W ω)`. -/
scoped syntax:max "ℒ[" term "](" term " | " term ")" : term

/-- `ℒ[μ] Y` is the pushforward law `μ.map Y`. -/
scoped syntax:max "ℒ[" term "] " term:max : term

scoped macro_rules
  | `(ℒ[$μ]($Y | $W)) => `(ReaderProbability.condLaw $μ $Y $W)
  | `(ℒ[$μ] $Y) => `(MeasureTheory.Measure.map $Y $μ)

/-- `𝒩(m, v)` denotes Mathlib's Gaussian measure `gaussianReal m v.toNNReal` on `ℝ`. -/
scoped notation "𝒩(" m ", " v ")" =>
  ProbabilityTheory.gaussianReal m (Real.toNNReal v)

/-- `Φ` denotes the standard normal cumulative distribution function `cdf (gaussianReal 0 1)`. -/
scoped notation "Φ" =>
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

instance instNullSingletonNormal01 :
    NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
  ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero

instance instNullSingletonNormal01ToNNReal :
    NullSingletonClass (ProbabilityTheory.gaussianReal 0 (Real.toNNReal 1)) :=
  ProbabilityTheory.nullSingletonClass_gaussianReal (by simp)

@[simp]
theorem normal_zero_one_eq :
    ProbabilityTheory.gaussianReal 0 (Real.toNNReal 1) = ProbabilityTheory.gaussianReal 0 1 := by
  simp

/-- Lower `a`-quantile `inf {t ∈ ℝ : a ≤ cdf μ t}` of a measure `μ : Measure ℝ`. -/
def measureQuantile (a : ℝ) (μ : Measure ℝ) : ℝ :=
  sInf {t : ℝ | a ≤ ProbabilityTheory.cdf μ t}

/-- `q[a] μ` denotes the lower `a`-quantile of `μ : Measure ℝ`. -/
scoped notation:max "q[" a "] " μ:max => ReaderProbability.measureQuantile a μ

/-- When `μ` has a strictly increasing CDF attaining `a` at `z`, `q[a] μ = z`. -/
theorem measureQuantile_eq_of_cdf_eq {μ : Measure ℝ} {a z : ℝ}
    (hstrict : StrictMono (ProbabilityTheory.cdf μ)) (hz : ProbabilityTheory.cdf μ z = a) :
    measureQuantile a μ = z := by
  unfold measureQuantile
  have hset : {t : ℝ | a ≤ ProbabilityTheory.cdf μ t} = Ici z := by
    ext t
    simp only [mem_ofPred_eq, ← hz, hstrict.le_iff_le, mem_Ici]
  rw [hset, csInf_Ici]

/-- For measurable `g : Ω → ℝ` under a probability measure `Q`, `q[a] (Q.map g)` agrees with
`sInf {t : ℝ | a ≤ Q.real {ω | g ω ≤ t}}`. -/
theorem measureQuantile_map {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) :
    measureQuantile a (Q.map g) = sInf {t : ℝ | a ≤ Q.real {ω | g ω ≤ t}} := by
  unfold measureQuantile
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hg measurableSet_Iic]
  rfl

/-! ## 2. Sequence limits, weak convergence of measures & random measures, and stochastic `oₚ`/`Oₚ` -/

/-- Sequence convergence `u_n → c` as `n → ∞`. -/
abbrev SeqTendsto {α : Type*} [TopologicalSpace α] (u : ℕ → α) (c : α) : Prop :=
  Tendsto u atTop (𝓝 c)

/-- `u ⟶ c` denotes `Tendsto u atTop (𝓝 c)`. -/
scoped infix:50 (priority := high) " ⟶ " => ReaderProbability.SeqTendsto

/-- Convergence in probability on a sequence of possibly different sample spaces. -/
def ConvergesInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E]
    (Pr : ∀ n, Measure (Ω n)) (X Y : ∀ n, Ω n → E) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n => (Pr n).real {ω | ε ≤ dist (X n ω) (Y n ω)}) atTop (𝓝 0)

scoped macro:50 X:term:51 " ⟶[" Pr:term "] " Y:term:51 : term =>
  `(ReaderProbability.ConvergesInProb $Pr $X $Y)

/-- Weak convergence of a sequence of measures `μ : ℕ → Measure E` to `ν : Measure E`,
defined via Mathlib's Lévy–Prokhorov distance `levyProkhorovDist (μ n) ν → 0`. -/
def MeasureWeaklyTo {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E]
    (μ : ℕ → Measure E) (ν : Measure E) : Prop :=
  Tendsto (fun n => levyProkhorovDist (μ n) ν) atTop (𝓝 0)

/-- Weak convergence in probability of a sequence of random measures `M : ∀ n, Ω n → Measure E`
to `ν : Measure E` under probability measures `Pr : ∀ n, Measure (Ω n)`. -/
def RandomMeasureWeaklyTo {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [MeasurableSpace E] [PseudoEMetricSpace E]
    (Pr : ∀ n, Measure (Ω n)) (M : ∀ n, Ω n → Measure E) (ν : Measure E) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto
    (fun n => (Pr n).real {ω | ε ≤ levyProkhorovDist (M n ω) ν}) atTop (𝓝 0)

/-- `μ ⇝ ν` denotes weak convergence of measures (`levyProkhorovDist (μ n) ν → 0`). -/
scoped infix:50 " ⇝ " => ReaderProbability.MeasureWeaklyTo

/-- `M ⇝[Pr] ν` denotes weak convergence of random measures `M n` to `ν` in `Pr n`-probability. -/
scoped syntax:50 term:51 " ⇝[" term "] " term:51 : term

scoped macro_rules
  | `($M ⇝[$Pr] $ν) => `(ReaderProbability.RandomMeasureWeaklyTo $Pr $M $ν)

/-- Inner probability `1 - μ.real Eᶜ` on a probability space: agrees with `μ.real E` on measurable
events, and remains exact (`innerProb (Pr n) E_n → 1 ↔ (Pr n).real E_nᶜ → 0`) on optimization or
uniqueness events whose measurability proof is omitted from the reader surface. -/
def innerProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) : ℝ :=
  1 - μ.real Eᶜ

theorem tendsto_innerProb_one_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) :
    Tendsto (fun n => innerProb (Pr n) (E n)) atTop (𝓝 1) ↔
      Tendsto (fun n => (Pr n).real (E n)ᶜ) atTop (𝓝 0) := by
  unfold innerProb
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_self] using tendsto_const_nhds (x := (1 : ℝ)).sub h
  · intro h
    simpa only [sub_zero] using tendsto_const_nhds (x := (1 : ℝ)).sub h

/-- Stochastic little-`o`: `X =oₚ[Pr] r` means `X_n / r_n → 0` in `Pr n`-probability. -/
def SmallOp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n => (Pr n).real {ω | ε ≤ |X n ω / r n|}) atTop (𝓝 0)

/-- Stochastic big-`O`: `X =Oₚ[Pr] r` means `{X_n / r_n}` is tight under `Pr n`. -/
def BigOp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
    (Pr n).real {ω | M < |X n ω / r n|} ≤ ε

scoped syntax:50 term:51 " =oₚ[" term "] " term:51 : term
scoped syntax:50 term:51 " =Oₚ[" term "] " term:51 : term

scoped macro_rules
  | `($X =oₚ[$Pr] $r) => `(ReaderProbability.SmallOp $Pr $X $r)
  | `($X =Oₚ[$Pr] $r) => `(ReaderProbability.BigOp $Pr $X $r)

theorem convergesInProb_zero_iff_smallOp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (r : ℕ → ℝ) :
    ((fun n ω => X n ω / r n) ⟶[Pr] (fun _ _ => (0 : ℝ))) ↔ X =oₚ[Pr] r := by
  simp only [ConvergesInProb, SmallOp, Real.dist_eq, sub_zero]

theorem smallOp_one_iff_vanishesInProbability
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) :
    (X =oₚ[Pr] (fun _ => (1 : ℝ))) ↔ InferenceToolkit.VanishesInProbability Pr atTop X := by
  simp [SmallOp, InferenceToolkit.VanishesInProbability, Real.norm_eq_abs]

@[simp]
theorem smallOp_inv_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (s : ℕ → ℝ) :
    (X =oₚ[Pr] (fun n => (s n)⁻¹)) ↔
      ∀ ε > (0 : ℝ), Tendsto (fun n => (Pr n).real {ω | ε ≤ |s n * X n ω|}) atTop (𝓝 0) := by
  simp only [SmallOp, div_inv_eq_mul, mul_comm]

/-- The polylogarithmic upper bound `a = Õ(b)` for real sequences. -/
def PolyLogBigO (a b : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n in atTop, |a n| ≤ C * Real.log (n : ℝ) ^ k * |b n|

scoped notation:50 a:51 " ≲ₗ " b:51 => ReaderProbability.PolyLogBigO a b

theorem PolyLogBigO.of_isBigO {a b : ℕ → ℝ} (h : a =O[atTop] b) : a ≲ₗ b := by
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp h
  exact ⟨C, hC, 0, by simpa only [pow_zero, mul_one, Real.norm_eq_abs] using hbound⟩

theorem PolyLogBigO.refl (a : ℕ → ℝ) : a ≲ₗ a :=
  PolyLogBigO.of_isBigO (Asymptotics.isBigO_refl _ _)

theorem PolyLogBigO.trans {a b c : ℕ → ℝ} (hab : a ≲ₗ b) (hbc : b ≲ₗ c) : a ≲ₗ c := by
  obtain ⟨C, hC, k, hk⟩ := hab
  obtain ⟨D, hD, l, hl⟩ := hbc
  refine ⟨C * D, mul_pos hC hD, k + l, ?_⟩
  filter_upwards [hk, hl] with n hn hn'
  calc
    |a n| ≤ C * Real.log n ^ k * |b n| := hn
    _ ≤ C * Real.log n ^ k * (D * Real.log n ^ l * |c n|) :=
      mul_le_mul_of_nonneg_left hn' (mul_nonneg hC.le (pow_nonneg (Real.log_natCast_nonneg n) k))
    _ = _ := by rw [pow_add]; ring

/-! ## 3. `[0, ∞]` moment notation and single-clause integrability equivalences -/

/-- `‖g‖_[q, μ]` denotes Mathlib's `[0, ∞]`-valued `L^q(μ)` norm `eLpNorm g (ENNReal.ofReal q) μ`. -/
scoped notation "‖" g "‖_[" q ", " μ "]" =>
  MeasureTheory.eLpNorm g (ENNReal.ofReal q) μ

/-- `[0, ∞]` moment equivalence: for an a.e.-nonnegative measurable function `g` and `C ≥ 0`,
a single `ℝ≥0∞` Lebesgue integral bound `∫⁻ ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal C` is
equivalent to the twin condition `Integrable g μ ∧ ∫ g ∂μ ≤ C`. -/
theorem lintegral_ofReal_le_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {C : ℝ} (hg_meas : AEStronglyMeasurable g μ) (hg_nn : 0 ≤ᵐ[μ] g) (hC : 0 ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) ≤ ENNReal.ofReal C ↔
      Integrable g μ ∧ (∫ ω, g ω ∂μ) ≤ C := by
  constructor
  · intro hle
    have hlt : (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) < ⊤ :=
      lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hfin : HasFiniteIntegral g μ := by
      rw [HasFiniteIntegral]
      have hae : (fun ω => ‖g ω‖ₑ) =ᵐ[μ] (fun ω => ENNReal.ofReal (g ω)) := by
        filter_upwards [hg_nn] with ω hω
        rw [Real.eNorm_eq_ofReal hω]
      rwa [lintegral_congr_ae hae]
    have hint : Integrable g μ := ⟨hg_meas, hfin⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas]
    calc (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ).toReal
        ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = C := ENNReal.toReal_ofReal hC
  · rintro ⟨hint, hbound⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint hg_nn]
    exact ENNReal.ofReal_le_ofReal hbound

/-- `[0, ∞]` `L^q` bound equivalence: for `1 ≤ q` and `C ≥ 0`, `‖f‖_[q, μ] ≤ ENNReal.ofReal C`
encodes `AEStronglyMeasurable f μ`, `Integrable (‖f ·‖^q) μ`, and `(∫ ‖f ω‖^q ∂μ)^(1/q) ≤ C`
in one clause (because `eLpNorm` evaluates to `∞` when `f` is not a.e. strongly measurable). -/
theorem eLpNorm_le_iff_integrable_rpow {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E} {q C : ℝ}
    (hq : 1 ≤ q) (hC : 0 ≤ C) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C ↔
      AEStronglyMeasurable f μ ∧ Integrable (fun ω => ‖f ω‖ ^ q) μ ∧
        (∫ ω, ‖f ω‖ ^ q ∂μ) ^ (1 / q) ≤ C := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqpt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro hle
    have hmem : MemLp f (ENNReal.ofReal q) μ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hf : AEStronglyMeasurable f μ := hmem.aestronglyMeasurable
    have hint : Integrable (fun ω => ‖f ω‖ ^ q) μ := by
      simpa [ENNReal.toReal_ofReal hq0.le] using hmem.integrable_norm_rpow hqp0 hqpt
    refine ⟨hf, hint, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 hqpt hf] at hle
    simp only [ENNReal.toReal_ofReal hq0.le] at hle
    have hae : (fun ω => ‖f ω‖ₑ ^ q) =ᵐ[μ] (fun ω => ENNReal.ofReal (‖f ω‖ ^ q)) :=
      ae_of_all _ fun ω => by
        dsimp only
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _)
        (by positivity)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hle
  · rintro ⟨hf, hint, hbound⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 hqpt hf]
    simp only [ENNReal.toReal_ofReal hq0.le]
    have hae : (fun ω => ‖f ω‖ₑ ^ q) =ᵐ[μ] (fun ω => ENNReal.ofReal (‖f ω‖ ^ q)) :=
      ae_of_all _ fun ω => by
        dsimp only
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _)
        (by positivity)]
    exact ENNReal.ofReal_le_ofReal hbound

/-- For an a.e.-nonnegative function `g`, `‖g‖_[1, μ] ≤ ENNReal.ofReal C` is equivalent to
`AEStronglyMeasurable g μ ∧ Integrable g μ ∧ ∫ g ∂μ ≤ C` (for example `‖exp (f²/s²)‖_[1, P] ≤ 2`). -/
theorem eLpNorm_one_nonneg_le_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} {C : ℝ} (hg_nn : 0 ≤ᵐ[μ] g) (hC : 0 ≤ C) :
    (‖g‖_[(1 : ℝ), μ]) ≤ ENNReal.ofReal C ↔
      AEStronglyMeasurable g μ ∧ Integrable g μ ∧ (∫ ω, g ω ∂μ) ≤ C := by
  rw [eLpNorm_le_iff_integrable_rpow le_rfl hC]
  have hae : (fun ω => ‖g ω‖ ^ (1 : ℝ)) =ᵐ[μ] g := by
    filter_upwards [hg_nn] with ω hω
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hω]
  refine and_congr_right fun _ => ?_
  rw [integrable_congr hae, integral_congr_ae hae, div_one, Real.rpow_one]

/-! ## 4. Polish / separable-metric weak-convergence bridges -/

/-- On a separable pseudometric space with open sets measurable, `μ ⇝ ν` (`levyProkhorovDist → 0`)
is equivalent to convergence in Mathlib's `ProbabilityMeasure E` topology. -/
theorem measureWeaklyTo_iff_tendsto_probabilityMeasure
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [SeparableSpace E] [OpensMeasurableSpace E]
    (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    (μ ⇝ ν) ↔
      Tendsto (β := ProbabilityMeasure E)
        (fun n => ⟨μ n, inferInstance⟩) atTop (𝓝 ⟨ν, inferInstance⟩) := by
  let pm : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, inferInstance⟩
  let pν : ProbabilityMeasure E := ⟨ν, inferInstance⟩
  change (μ ⇝ ν) ↔ Tendsto pm atTop (𝓝 pν)
  rw [(LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)).isInducing.tendsto_nhds_iff]
  change MeasureWeaklyTo μ ν ↔
    Tendsto (fun n => LevyProkhorov.ofMeasure (pm n)) atTop (𝓝 (LevyProkhorov.ofMeasure pν))
  rw [Metric.tendsto_nhds]
  unfold MeasureWeaklyTo
  rw [Metric.tendsto_nhds]
  simp only [LevyProkhorov.dist_probabilityMeasure_def, pm, pν, ProbabilityMeasure.coe_mk,
    Real.dist_eq, sub_zero]
  refine ⟨fun h ε hε => (h ε hε).mono fun n hn => (le_abs_self _).trans_lt hn,
    fun h ε hε => (h ε hε).mono fun n hn => ?_⟩
  have hnn : 0 ≤ levyProkhorovDist (μ n) ν := ENNReal.toReal_nonneg
  rwa [abs_of_nonneg hnn]

/-- On a separable pseudometric space, `(fun n => ℒ[Pr n] (X n)) ⇝ ν` for a.e.-measurable `X n` is
equivalent to Mathlib's `TendstoInDistribution X atTop id Pr ν`. -/
theorem measureWeaklyTo_map_iff_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [SeparableSpace E] [OpensMeasurableSpace E]
    (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
    {X : ∀ n, Ω n → E} (hX : ∀ n, AEMeasurable (X n) (Pr n))
    (ν : Measure E) [IsProbabilityMeasure ν] :
    ((fun n => ℒ[Pr n] (X n)) ⇝ ν) ↔ TendstoInDistribution X atTop id Pr ν := by
  rw [measureWeaklyTo_iff_tendsto_probabilityMeasure]
  constructor
  · intro h
    refine ⟨hX, aemeasurable_id, ?_⟩
    simpa only [Measure.map_id] using h
  · intro h
    simpa only [Measure.map_id] using h.tendsto

/-! ## 5. Quantitative Pólya ↔ Lévy–Prokhorov equivalence on `ℝ` -/

/-- The CDF of any atomless probability measure on `ℝ` is uniformly continuous. -/
theorem uniformContinuous_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    UniformContinuous (ProbabilityTheory.cdf ν) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp
    ((tendsto_cdf_atBot ν).eventually (eventually_lt_nhds (half_pos hε)))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_cdf_atTop ν).eventually (eventually_gt_nhds (by linarith : 1 - ε / 2 < 1)))
  set R := max (|A| + 1) (|B| + 1)
  have hRA : -R ≤ A := by
    have : |A| + 1 ≤ R := le_max_left _ _
    linarith [neg_abs_le A]
  have hBR : B ≤ R := by
    have : |B| + 1 ≤ R := le_max_right _ _
    linarith [le_abs_self B]
  have huc := (isCompact_Icc (a := -R - 2) (b := R + 2)).uniformContinuousOn_of_continuous
    (InferenceToolkit.continuous_cdf ν).continuousOn
  obtain ⟨δ₀, hδ₀, hδ₀_on⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), ?_⟩
  intro a b hab
  have hab_half : |a - b| < 1 / 2 := by
    rw [← Real.dist_eq]
    exact lt_of_lt_of_le hab (min_le_right _ _)
  have hab_bounds := abs_lt.mp hab_half
  by_cases ha1 : a < -R - 1
  · have haA : a ≤ A := by linarith
    have hbA : b ≤ A := by linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [cdf_nonneg ν a, cdf_nonneg ν b, hA a haA, hA b hbA]
  · by_cases ha2 : R + 1 < a
    · have haB : B ≤ a := by linarith
      have hbB : B ≤ b := by linarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [cdf_le_one ν a, cdf_le_one ν b, hB a haB, hB b hbB]
    · exact hδ₀_on a ⟨by linarith, by linarith⟩ b ⟨by linarith, by linarith⟩
        (lt_of_lt_of_le hab (min_le_left _ _))

/-- Quantitative Lévy–Prokhorov → uniform CDF bound on `ℝ` for an atomless target `ν`:
for every `ε > 0` there is `δ > 0` (depending only on `ν` and `ε`) such that any probability
measure `μ` with `levyProkhorovDist μ ν < δ` satisfies `∀ x, |cdf μ x - cdf ν x| ≤ ε`. -/
theorem exists_uniform_cdf_le_of_levyProkhorovDist_lt
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      levyProkhorovDist μ ν < δ →
      ∀ x : ℝ, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| ≤ ε := by
  obtain ⟨δ₁, hδ₁, huc⟩ :=
    Metric.uniformContinuous_iff.mp (uniformContinuous_cdf ν) (ε / 2) (half_pos hε)
  set δ := min (δ₁ / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hε)
  have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hδ_le : δ ≤ ε / 2 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  intro μ _ hLP x
  have hED : levyProkhorovEDist μ ν < ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top μ ν)]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hLP
  have hthick_hi : Metric.thickening (ENNReal.ofReal δ).toReal (Iic x) ⊆ Iic (x + δ) := by
    rw [ENNReal.toReal_ofReal hδ.le]
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
    simp only [mem_Iic, Real.dist_eq] at hz hyz ⊢
    linarith [(abs_lt.mp hyz).2]
  have hhi_enn : μ (Iic x) ≤ ν (Iic (x + δ)) + ENNReal.ofReal δ :=
    (left_measure_le_of_levyProkhorovEDist_lt hED measurableSet_Iic).trans
      (add_le_add_left (measure_mono hthick_hi) _)
  rw [← ofReal_cdf μ x, ← ofReal_cdf ν (x + δ),
    ← ENNReal.ofReal_add (cdf_nonneg ν _) hδ.le] at hhi_enn
  have hhi : ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf ν (x + δ) + δ :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (cdf_nonneg ν _) hδ.le)).mp hhi_enn
  have hthick_lo : Metric.thickening (ENNReal.ofReal δ).toReal (Iic (x - δ)) ⊆ Iic x := by
    rw [ENNReal.toReal_ofReal hδ.le]
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
    simp only [mem_Iic, Real.dist_eq] at hz hyz ⊢
    linarith [(abs_lt.mp hyz).2]
  have hlo_enn : ν (Iic (x - δ)) ≤ μ (Iic x) + ENNReal.ofReal δ :=
    (right_measure_le_of_levyProkhorovEDist_lt hED measurableSet_Iic).trans
      (add_le_add_left (measure_mono hthick_lo) _)
  rw [← ofReal_cdf ν (x - δ), ← ofReal_cdf μ x,
    ← ENNReal.ofReal_add (cdf_nonneg μ _) hδ.le] at hlo_enn
  have hlo : ProbabilityTheory.cdf ν (x - δ) ≤ ProbabilityTheory.cdf μ x + δ :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg (cdf_nonneg μ _) hδ.le)).mp hlo_enn
  have hnu_hi : |ProbabilityTheory.cdf ν (x + δ) - ProbabilityTheory.cdf ν x| < ε / 2 := by
    rw [← Real.dist_eq]
    apply huc
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact hδ_lt_δ₁
  have hnu_lo : |ProbabilityTheory.cdf ν (x - δ) - ProbabilityTheory.cdf ν x| < ε / 2 := by
    rw [← Real.dist_eq]
    apply huc
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    exact hδ_lt_δ₁
  rw [abs_le]
  constructor
  · linarith [(abs_lt.mp hnu_lo).1]
  · linarith [(abs_lt.mp hnu_hi).2]

private theorem measureReal_Ioc_eq_cdf_sub (κ : Measure ℝ) [IsProbabilityMeasure κ]
    {a b : ℝ} (hab : a ≤ b) :
    κ.real (Ioc a b) = ProbabilityTheory.cdf κ b - ProbabilityTheory.cdf κ a := by
  have hu : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
  have hd : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
  have hunion := measureReal_union (μ := κ) hd measurableSet_Ioc
  rw [hu] at hunion
  rw [cdf_eq_real, cdf_eq_real]
  linarith

private theorem measureReal_Ioi_eq_one_sub_cdf (κ : Measure ℝ) [IsProbabilityMeasure κ] (a : ℝ) :
    κ.real (Ioi a) = 1 - ProbabilityTheory.cdf κ a := by
  have hu : Iic a ∪ Ioi a = univ := Iic_union_Ioi
  have hd : Disjoint (Iic a) (Ioi a) := Iic_disjoint_Ioi le_rfl
  have hunion := measureReal_union (μ := κ) hd measurableSet_Ioi
  rw [hu, probReal_univ] at hunion
  rw [cdf_eq_real]
  linarith

/-- Quantitative uniform CDF → Lévy–Prokhorov bound on `ℝ` for *any* target probability measure `ν`:
for every `ε > 0` there is `η > 0` (depending only on `ν` and `ε`) such that any probability
measure `μ` with `∀ x, |cdf μ x - cdf ν x| ≤ η` satisfies `levyProkhorovDist μ ν ≤ ε`. -/
theorem exists_levyProkhorovDist_le_of_uniform_cdf_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ x : ℝ, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| ≤ η) →
      levyProkhorovDist μ ν ≤ ε := by
  classical
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp
    ((tendsto_cdf_atBot ν).eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ε / 8)))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_cdf_atTop ν).eventually (eventually_ge_nhds (by linarith : 1 - ε / 8 < 1)))
  set step := ε / 2
  have hstep : 0 < step := half_pos hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (|A| / step) (|B| / step))
  set N := N₀ + 1
  set R := (N : ℝ) * step
  have hN_gt : max (|A| / step) (|B| / step) < (N : ℝ) := by
    exact lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_self N₀)
  have hRA : -R ≤ A := by
    have : |A| / step < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    have : |A| < R := (div_lt_iff₀ hstep).mp this
    linarith [neg_abs_le A]
  have hBR : B ≤ R := by
    have : |B| / step < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have : |B| < R := (div_lt_iff₀ hstep).mp this
    linarith [le_abs_self B]
  set m := 2 * N
  let cell : Fin m → Set ℝ := fun k =>
    Ioc (-R + (k.1 : ℝ) * step) (-R + ((k.1 + 1 : ℕ) : ℝ) * step)
  have hcell_le (k : Fin m) :
      -R + (k.1 : ℝ) * step ≤ -R + ((k.1 + 1 : ℕ) : ℝ) * step := by
    push_cast; linarith
  have hcell_disj : ∀ (k₁ k₂ : Fin m), k₁ ≠ k₂ → Disjoint (cell k₁) (cell k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hk : ((k₁.1 + 1 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
      have : -R + ((k₁.1 + 1 : ℕ) : ℝ) * step ≤ -R + (k₂.1 : ℝ) * step := by
        nlinarith
      linarith [hy₁.2, hy₂.1]
    · have hk : ((k₂.1 + 1 : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
      have : -R + ((k₂.1 + 1 : ℕ) : ℝ) * step ≤ -R + (k₁.1 : ℝ) * step := by
        nlinarith
      linarith [hy₂.2, hy₁.1]
  have hcell_cover : Ioc (-R) R ⊆ ⋃ k : Fin m, cell k := by
    intro y hy
    set t := (y + R) / step
    have ht_pos : 0 < t := div_pos (by linarith [hy.1]) hstep
    have ht_le : t ≤ (m : ℝ) := by
      rw [div_le_iff₀ hstep]
      have hmR : (m : ℝ) * step = 2 * R := by
        simp only [m, R]; push_cast; ring
      linarith [hy.2, hmR]
    have hceil_pos : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht_pos).ne'
    have hceil_le : ⌈t⌉₊ ≤ m := Nat.ceil_le.mpr ht_le
    let j : ℕ := ⌈t⌉₊ - 1
    have hj_lt : j < m := by omega
    refine mem_iUnion.mpr ⟨⟨j, hj_lt⟩, ?_⟩
    have hj1 : ((j + 1 : ℕ) : ℝ) = (⌈t⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hceil_pos
    have h_upper : y ≤ -R + ((j + 1 : ℕ) : ℝ) * step := by
      have : t ≤ ((j + 1 : ℕ) : ℝ) := by rw [hj1]; exact Nat.le_ceil t
      have := (div_le_iff₀ hstep).mp this
      linarith
    have h_lower : -R + (j : ℝ) * step < y := by
      have hjt : (j : ℝ) < t := by
        by_contra hnot
        have : ⌈t⌉₊ ≤ j := Nat.ceil_le.mpr (not_lt.mp hnot)
        omega
      have := (lt_div_iff₀ hstep).mp hjt
      linarith
    exact ⟨h_lower, h_upper⟩
  set η := ε / (8 * ((m : ℝ) + 2))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, ?_⟩
  intro μ _ hcdf
  refine levyProkhorovDist_le_of_forall_le μ ν hε.le fun δ B hδ _ => ?_
  let J : Finset (Fin m) := Finset.univ.filter fun k => (B ∩ cell k).Nonempty
  have hB_sub : B ⊆ ((⋃ k ∈ J, cell k) ∪ Iic (-R)) ∪ Ioi R := by
    intro y hyB
    by_cases hyR : R < y
    · exact Or.inr hyR
    · left
      by_cases hyL : y ≤ -R
      · exact Or.inr hyL
      · left
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hcell_cover ⟨not_le.mp hyL, not_lt.mp hyR⟩)
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨y, hyB, hk⟩⟩, hk⟩
  have hJ_thick : (⋃ k ∈ J, cell k) ⊆ Metric.thickening δ B := by
    intro w hw
    obtain ⟨k, hkJ, hwk⟩ := mem_iUnion₂.mp hw
    obtain ⟨z, hzB, hzk⟩ := (Finset.mem_filter.mp hkJ).2
    refine Metric.mem_thickening_iff.mpr ⟨z, hzB, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hwk.1; have h2 := hwk.2; have h3 := hzk.1; have h4 := hzk.2
    have hstep1 : -R + ((k.1 + 1 : ℕ) : ℝ) * step = -R + (k.1 : ℝ) * step + step := by
      push_cast; ring
    have hstep_def : step = ε / 2 := rfl
    constructor <;> linarith
  have hcell_diff (k : Fin m) : μ.real (cell k) ≤ ν.real (cell k) + 2 * η := by
    rw [measureReal_Ioc_eq_cdf_sub μ (hcell_le k), measureReal_Ioc_eq_cdf_sub ν (hcell_le k)]
    have h1 := abs_le.mp (hcdf (-R + ((k.1 + 1 : ℕ) : ℝ) * step))
    have h2 := abs_le.mp (hcdf (-R + (k.1 : ℝ) * step))
    linarith
  have hL : μ.real (Iic (-R)) ≤ ε / 8 + η := by
    rw [← cdf_eq_real]
    have h1 := (abs_le.mp (hcdf (-R))).2
    have h2 := hA (-R) hRA
    linarith
  have hR_tail : μ.real (Ioi R) ≤ ε / 8 + η := by
    rw [measureReal_Ioi_eq_one_sub_cdf μ]
    have h1 := (abs_le.mp (hcdf R)).1
    have h2 := hB R hBR
    linarith
  have hdisjJ : Set.PairwiseDisjoint (↑J : Set (Fin m)) cell :=
    fun k₁ _ k₂ _ hne => hcell_disj k₁ k₂ hne
  have hnu_sum : ∑ k ∈ J, ν.real (cell k) = ν.real (⋃ k ∈ J, cell k) := by
    have henn := measure_biUnion_finset hdisjJ (fun _ _ => measurableSet_Ioc) (μ := ν)
    simp only [measureReal_def]
    rw [henn, ENNReal.toReal_sum fun k _ => measure_ne_top ν _]
  have hmu_union : μ.real (⋃ k ∈ J, cell k) ≤ ∑ k ∈ J, μ.real (cell k) := by
    have henn := measure_biUnion_finset hdisjJ (fun _ _ => measurableSet_Ioc) (μ := μ)
    simp only [measureReal_def]
    rw [henn, ENNReal.toReal_sum fun k _ => measure_ne_top μ _]
  have hcard : (J.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin m)
  have hmu_B : μ.real B ≤ ν.real (Metric.thickening δ B) + δ := by
    calc μ.real B
        ≤ μ.real (((⋃ k ∈ J, cell k) ∪ Iic (-R)) ∪ Ioi R) :=
          measureReal_mono hB_sub (measure_ne_top μ _)
      _ ≤ μ.real ((⋃ k ∈ J, cell k) ∪ Iic (-R)) + μ.real (Ioi R) :=
          measureReal_union_le _ _
      _ ≤ μ.real (⋃ k ∈ J, cell k) + μ.real (Iic (-R)) + μ.real (Ioi R) := by
          linarith [measureReal_union_le (μ := μ) (⋃ k ∈ J, cell k) (Iic (-R))]
      _ ≤ (∑ k ∈ J, (ν.real (cell k) + 2 * η)) + (ε / 8 + η) + (ε / 8 + η) := by
          have hsum_le : ∑ k ∈ J, μ.real (cell k) ≤ ∑ k ∈ J, (ν.real (cell k) + 2 * η) :=
            Finset.sum_le_sum fun k _ => hcell_diff k
          linarith [hmu_union, hsum_le, hL, hR_tail]
      _ = (∑ k ∈ J, ν.real (cell k)) + 2 * ((J.card : ℝ) + 1) * η + ε / 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ν.real (Metric.thickening δ B) + 2 * ((m : ℝ) + 1) * η + ε / 4 := by
          rw [hnu_sum]
          have hmono := measureReal_mono hJ_thick (measure_ne_top ν _)
          nlinarith
      _ ≤ ν.real (Metric.thickening δ B) + δ := by
          have hm_pos : (0 : ℝ) < 8 * ((m : ℝ) + 2) := by positivity
          have hη_bound : 2 * ((m : ℝ) + 1) * η ≤ ε / 4 := by
            simp only [η]
            rw [mul_div_assoc', div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
            linarith
          linarith
  have hδ_pos : 0 ≤ δ := le_trans hε.le hδ.le
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ B),
    ← ENNReal.ofReal_toReal (measure_ne_top ν (Metric.thickening δ B)),
    ← measureReal_def, ← measureReal_def,
    ← ENNReal.ofReal_add measureReal_nonneg hδ_pos]
  exact ENNReal.ofReal_le_ofReal hmu_B

/-- Unconditional Pólya ↔ Lévy–Prokhorov equivalence on `ℝ` for an atomless target `ν`:
`μ ⇝ ν` iff `cdf (μ n)` converges uniformly to `cdf ν`. -/
theorem measureWeaklyTo_atomless_iff_uniform_cdf
    (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (μ ⇝ ν) ↔
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
        ∀ x : ℝ, |ProbabilityTheory.cdf (μ n) x - ProbabilityTheory.cdf ν x| ≤ ε := by
  constructor
  · intro hLP ε hε
    obtain ⟨δ, hδ, hbound⟩ := exists_uniform_cdf_le_of_levyProkhorovDist_lt ν hε
    have hev := (Metric.tendsto_nhds.mp hLP) δ hδ
    filter_upwards [hev] with n hn x
    have hnn : 0 ≤ levyProkhorovDist (μ n) ν := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
    exact hbound (μ n) hn x
  · intro hcdf
    rw [MeasureWeaklyTo, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hbound⟩ := exists_levyProkhorovDist_le_of_uniform_cdf_le ν (half_pos hε)
    filter_upwards [hcdf η hη] with n hn
    have hnn : 0 ≤ levyProkhorovDist (μ n) ν := ENNReal.toReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact lt_of_le_of_lt (hbound (μ n) hn) (half_lt_self hε)

/-- Random-measure Pólya ↔ Lévy–Prokhorov equivalence on `ℝ` for an atomless target `ν`:
`M ⇝[Pr] ν` iff `sup_x |cdf (M n ω) x - cdf ν x| → 0` in `Pr n`-probability. -/
theorem randomMeasureWeaklyTo_atomless_iff_uniform_cdf
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (Pr n)]
    (M : ∀ n, Ω n → Measure ℝ) [∀ n ω, IsProbabilityMeasure (M n ω)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (M ⇝[Pr] ν) ↔
      ∀ ε > (0 : ℝ), Tendsto
        (fun n => (Pr n).real
          {ω | ∃ x : ℝ, ε < |ProbabilityTheory.cdf (M n ω) x - ProbabilityTheory.cdf ν x|})
        atTop (𝓝 0) := by
  constructor
  · intro hLP ε hε
    obtain ⟨δ, hδ, hbound⟩ := exists_uniform_cdf_le_of_levyProkhorovDist_lt ν hε
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (hLP δ hδ)
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    obtain ⟨x, hx⟩ := hω
    by_contra hlt
    exact not_le.mpr hx (hbound (M n ω) (not_le.mp hlt) x)
  · intro hcdf ε hε
    obtain ⟨η, hη, hbound⟩ := exists_levyProkhorovDist_le_of_uniform_cdf_le ν (half_pos hε)
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (hcdf η hη)
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    by_contra hnot
    simp only [mem_ofPred_eq, not_exists, not_lt] at hnot
    have hle := hbound (M n ω) hnot
    have hω' : ε ≤ levyProkhorovDist (M n ω) ν := hω
    linarith

/-! ## 6. Disintegration / regular conditional distribution bridges on product spaces -/

/-- Uniqueness of `condDistrib` from `HasCondDistrib`: if `Y` has conditional distribution kernel
`κ` given `X` under `P`, then `ℒ[P](Y | X) =ᵐ[P] fun ω => κ (X ω)`. -/
theorem condLaw_ae_eq_of_hasCondDistrib
    {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → E} {X : Ω → β}
    {κ : Kernel β E} [IsFiniteKernel κ]
    (h : HasCondDistrib Y X κ P) :
    (ℒ[P](Y | X)) =ᵐ[P] fun ω => κ (X ω) := by
  have hcomp : (P.map X) ⊗ₘ condDistrib Y X P = (P.map X) ⊗ₘ κ :=
    (compProd_map_condDistrib h.aemeasurable_fst h.aemeasurable_snd).trans h.map_eq
  exact ae_of_ae_map h.aemeasurable_fst (Kernel.ae_eq_of_compProd_eq hcomp)

/-- On a product probability space `P₁.prod P₂`, for any jointly measurable `Y : Ω₁ × Ω₂ → E`
and any measurable conditioning map `w : Ω₁ → β` admitting a measurable left-inverse `g : β → Ω₁`
(`∀ x, g (w x) = x` — for instance `w = Prod.fst` with `g = id`, or `w = empiricalMeasure` with
`g = untagEmpirical`), the regular conditional distribution `ℒ[P₁.prod P₂](Y | w ∘ Prod.fst)`
agrees `(P₁.prod P₂)`-almost everywhere with `p ↦ P₂.map (fun α => Y (p.1, α))`. -/
theorem condLaw_prod_retract_ae_eq
    {Ω₁ Ω₂ β E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    {Y : Ω₁ × Ω₂ → E} (hY : Measurable Y)
    {w : Ω₁ → β} (hw : Measurable w) {g : β → Ω₁} (hg : Measurable g)
    (hgw : ∀ x, g (w x) = x) :
    (ℒ[P₁.prod P₂](Y | fun p => w p.1)) =ᵐ[P₁.prod P₂]
      fun p => P₂.map (fun α => Y (p.1, α)) := by
  let κ₀ : Kernel Ω₁ (Ω₁ × Ω₂) := Kernel.id ×ₖ Kernel.const Ω₁ P₂
  have hbase : HasCondDistrib id Prod.fst κ₀ (P₁.prod P₂) := by
    refine ⟨(measurable_fst.prodMk measurable_id).aemeasurable, ?_⟩
    have hfst : (P₁.prod P₂).map Prod.fst = P₁ := Measure.fst_prod
    rw [hfst]
    ext s hs
    have hm : Measurable (fun ω : Ω₁ × Ω₂ => (ω.1, id ω)) :=
      measurable_fst.prodMk measurable_id
    rw [Measure.map_apply hm hs, Measure.compProd_apply hs, Measure.prod_apply (hs.preimage hm)]
    refine lintegral_congr fun x => ?_
    rw [Kernel.id_prod_apply' _ _ (measurable_prodMk_left hs), Kernel.const_apply]
    rfl
  have hY_fst : HasCondDistrib Y Prod.fst (κ₀.map Y) (P₁.prod P₂) :=
    hbase.comp_left hY
  let κw : Kernel β E := (κ₀.map Y).comap g hg
  have hcomap_eq : κw.comap w hw = κ₀.map Y := by
    ext x s hs
    simp [κw, Kernel.comap_apply, hgw x]
  have hY_w : HasCondDistrib Y (w ∘ Prod.fst) κw (P₁.prod P₂) := by
    apply HasCondDistrib.comp_right (hf := hw)
    rw [hcomap_eq]
    exact hY_fst
  refine (condLaw_ae_eq_of_hasCondDistrib hY_w).trans (ae_of_all _ fun p => ?_)
  change (κ₀.map Y) (g (w p.1)) = P₂.map (Y ∘ Prod.mk p.1)
  rw [hgw p.1, Kernel.map_apply _ hY, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  ext s hs
  rw [Measure.map_apply hY hs, Measure.map_apply (hY.comp measurable_prodMk_left) hs,
    Measure.prod_apply (hs.preimage hY),
    lintegral_dirac' _ (measurable_measure_prodMk_left (hs.preimage hY))]
  rfl

/-- Specialization of `condLaw_prod_retract_ae_eq` to `w = id`: conditioning on the first factor
`Prod.fst` of a product probability space `P₁.prod P₂`. -/
theorem condLaw_prod_fst_ae_eq
    {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    {Y : Ω₁ × Ω₂ → E} (hY : Measurable Y) :
    (ℒ[P₁.prod P₂](Y | Prod.fst)) =ᵐ[P₁.prod P₂]
      fun p => P₂.map (fun α => Y (p.1, α)) :=
  condLaw_prod_retract_ae_eq P₁ P₂ hY measurable_id measurable_id (fun _ => rfl)

/-- Direct `↔` bridge from conditional random-measure convergence `ℒ[P₁ n × P₂ n](T n | w n ∘ fst) ⇝[P₁ × P₂] 𝒩(0, 1)`
to `InferenceToolkit.CondTracks P₁ P₂ T` whenever `w n` has a measurable left-inverse `g n`
on positive rows (or eventually). -/
theorem randomMeasureWeaklyTo_condLaw_normal_iff_condTracks
    {Ω₁ Ω₂ β : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    [∀ n, MeasurableSpace (β n)]
    (P₁ : ∀ n, Measure (Ω₁ n)) [∀ n, IsProbabilityMeasure (P₁ n)]
    (P₂ : ∀ n, Measure (Ω₂ n)) [∀ n, IsProbabilityMeasure (P₂ n)]
    {T : ∀ n, Ω₁ n × Ω₂ n → ℝ} (hT : ∀ᶠ n in atTop, Measurable (T n))
    {w : ∀ n, Ω₁ n → β n} {g : ∀ n, β n → Ω₁ n}
    (hwg : ∀ᶠ n in atTop, Measurable (w n) ∧ Measurable (g n) ∧ ∀ x, g n (w n x) = x) :
    ((fun n => ℒ[(P₁ n).prod (P₂ n)](T n | fun p => w n p.1))
        ⇝[fun n => (P₁ n).prod (P₂ n)] 𝒩(0, 1)) ↔
      InferenceToolkit.CondTracks P₁ P₂ T := by
  have heq : ∀ ε : ℝ, ∀ᶠ n in atTop,
      ((P₁ n).prod (P₂ n)).real
        {p | ε ≤ levyProkhorovDist (ℒ[(P₁ n).prod (P₂ n)](T n | fun q => w n q.1) p) 𝒩(0, 1)} =
      (P₁ n).real
        {x | ε ≤ levyProkhorovDist ((P₂ n).map (fun α => T n (x, α))) 𝒩(0, 1)} := by
    intro ε
    filter_upwards [hT, hwg] with n hTn ⟨hwn, hgn, hgwn⟩
    have hae := condLaw_prod_retract_ae_eq (P₁ n) (P₂ n) hTn hwn hgn hgwn
    have hset :
        ({p : Ω₁ n × Ω₂ n |
            ε ≤ levyProkhorovDist (ℒ[(P₁ n).prod (P₂ n)](T n | fun q => w n q.1) p) 𝒩(0, 1)} :
          Set (Ω₁ n × Ω₂ n)) =ᵐ[(P₁ n).prod (P₂ n)]
        ({x : Ω₁ n | ε ≤ levyProkhorovDist ((P₂ n).map (fun α => T n (x, α))) 𝒩(0, 1)} ×ˢ
          (univ : Set (Ω₂ n))) := by
      filter_upwards [hae] with p hp
      simp [Set.mem_prod, hp]
    rw [measureReal_congr hset, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    rfl
  have hstep1 :
      ((fun n => ℒ[(P₁ n).prod (P₂ n)](T n | fun p => w n p.1))
          ⇝[fun n => (P₁ n).prod (P₂ n)] 𝒩(0, 1)) ↔
        ((fun n x => (P₂ n).map (fun α => T n (x, α))) ⇝[P₁] 𝒩(0, 1)) := by
    simp only [RandomMeasureWeaklyTo]
    exact forall₂_congr fun ε _ => tendsto_congr' (heq ε)
  rw [hstep1, randomMeasureWeaklyTo_atomless_iff_uniform_cdf]
  simp only [InferenceToolkit.CondTracks]
  refine forall₂_congr fun ε _ => tendsto_congr' ?_
  filter_upwards [hT] with n hTn
  congr 1
  ext x
  have hTx : Measurable (fun α : Ω₂ n => T n (x, α)) :=
    hTn.comp (measurable_const.prodMk measurable_id)
  simp only [mem_ofPred_eq, normal_zero_one_eq]
  refine exists_congr fun t => ?_
  rw [ProbabilityTheory.cdf_eq_real ((P₂ n).map (fun α => T n (x, α))),
    map_measureReal_apply hTx measurableSet_Iic]
  rfl

end ReaderProbability
