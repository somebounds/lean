/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-! # Observation records, empirical-process measures, and measurable untagging

For unit laws `Pᵢ : Fin n → Measure Ω`, a random variable `f : Ω → W` is the same function
for every unit. The laws can differ. With `sample permuted : Fin n → Ω` and nonnegative
bootstrap weights `α : Fin n → ℝ≥0`, use local names for the four measures on `Ω`.

```lean
open scoped ProbabilityTheory
local notation "P" => averageLaw Pᵢ
local notation "P̂" => empiricalLaw sample
local notation "P̂*" => weightedEmpiricalLaw α sample
local notation "P̂†" => empiricalLaw permuted
```

Mathlib then reads `P[f]`, `P̂[f]`, `P̂*[f]` and `P̂†[f]` as integrals. Here `permuted`
contains the records after the permutation of interest, such as reassignment of treatment.
Reordering whole records alone leaves the empirical law unchanged.

* `Observed V` (and alias `ObsRecord V`): the observed unit record `(X, D, Y)` enforcing the
  observation boundary by type so estimators, duals, weights, and resampling statistics cannot
  access latent quantities.
* `pooledMeasure`, `empiricalMeasure`, and `weightedEmpiricalMeasure`: measures on `Fin n × Z`
  (retaining unit tags `Fin n` so tied covariate atoms keep distinct unit indices for primal
  weights `ωᵢ`), unifying population functionals (`P`), sample functionals (`ℙₙ`), and
  multiplier/Bayesian/multinomial bootstrap functionals (`ℙₙ*`) as actual Mathlib `Measure`s so
  Mathlib's built-in `μ[f]` and `Var[f; μ]` apply directly.
* `measurable_empiricalMeasure` and `untagEmpirical`: constructive Giry-measurable left-inverse
  recovering `sample : Fin n → Z` from `empiricalMeasure sample : Measure (Fin n × Z)` on any
  standard Borel space `Z`, so regular conditional distributions `ℒ[ℙ](Y | ℙₙ)` given the
  empirical measure reduce almost surely to the resampling law given the sample.
* 1-line `scoped notation` aliases over standard Mathlib primitives:
  * `𝟏{p}` (`indEvent p`, real-valued event indicator without `[Decidable p]` friction)
  * `u ⊗ v` (`Matrix.vecMulVec u v`, vector outer product)
  * `‖v‖₂` (`l2Norm v`, explicit Euclidean `ℓ₂` norm on `Fin d → ℝ`, avoiding `ℓ_∞` `Pi.norm`)
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ReaderMeasures

/-- Observed unit record `(X, D, Y)` for causal/panel estimators with covariate/history type `V`.
Typing statistical procedures on `Observed V` guarantees by type checking alone that they depend
only on observable data. -/
structure Observed (V : Type*) where
  X : V
  D : ℝ
  Y : ℝ

/-- Backwards-compatible alias for `Observed`. -/
abbrev ObsRecord (V : Type*) := Observed V

section Measures

variable {n : ℕ} {Z : Type*} [MeasurableSpace Z]

/-! ## Laws on a common unit space -/

/-- Population law averaged over the units. -/
def averageLaw (P : Fin n → Measure Z) : Measure Z :=
  (n : ℝ≥0)⁻¹ • ∑ i, P i

/-- Empirical law of the sample on the unit space. -/
def empiricalLaw (sample : Fin n → Z) : Measure Z :=
  averageLaw fun i => Measure.dirac (sample i)

/-- Bootstrap measure with mass `α i / n` contributed by unit `i`. -/
def weightedEmpiricalLaw (α : Fin n → ℝ≥0) (sample : Fin n → Z) : Measure Z :=
  averageLaw fun i => α i • Measure.dirac (sample i)

@[simp]
theorem weightedEmpiricalLaw_one (sample : Fin n → Z) :
    weightedEmpiricalLaw (1 : Fin n → ℝ≥0) sample = empiricalLaw sample := by
  simp [weightedEmpiricalLaw, empiricalLaw]

theorem averageLaw_isProbability (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    (hn : 0 < n) : IsProbabilityMeasure (averageLaw P) := by
  refine ⟨?_⟩
  have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hpos : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  simp [averageLaw, ENNReal.smul_def, ENNReal.coe_inv hpos, ENNReal.inv_mul_cancel hne]

instance instIsProbabilityAverageLaw (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    [NeZero n] : IsProbabilityMeasure (averageLaw P) :=
  averageLaw_isProbability P (Nat.pos_of_ne_zero (NeZero.ne n))

theorem empiricalLaw_isProbability (sample : Fin n → Z) (hn : 0 < n) :
    IsProbabilityMeasure (empiricalLaw sample) :=
  averageLaw_isProbability (fun i => Measure.dirac (sample i)) hn

instance instIsProbabilityEmpiricalLaw (sample : Fin n → Z) [NeZero n] :
    IsProbabilityMeasure (empiricalLaw sample) :=
  empiricalLaw_isProbability sample (Nat.pos_of_ne_zero (NeZero.ne n))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem integral_averageLaw (P : Fin n → Measure Z) (f : Z → W)
    (hf : ∀ i, Integrable f (P i)) :
    (∫ z, f z ∂averageLaw P) = (n : ℝ)⁻¹ • ∑ i, ∫ z, f z ∂P i := by
  rw [averageLaw, integral_smul_nnreal_measure, integral_finsetSum_measure (fun i _ => hf i)]
  simp [NNReal.smul_def]

section
variable [MeasurableSingletonClass Z] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [CompleteSpace W]

theorem integral_empiricalLaw (sample : Fin n → Z) (f : Z → W) :
    (∫ z, f z ∂empiricalLaw sample) = (n : ℝ)⁻¹ • ∑ i, f (sample i) := by
  rw [empiricalLaw, integral_averageLaw _ _ (fun _ => integrable_dirac (by simp))]
  simp

theorem integral_weightedEmpiricalLaw (α : Fin n → ℝ≥0) (sample : Fin n → Z) (f : Z → W) :
    (∫ z, f z ∂weightedEmpiricalLaw α sample) =
      (n : ℝ)⁻¹ • ∑ i, (α i : ℝ) • f (sample i) := by
  rw [weightedEmpiricalLaw, integral_averageLaw _ _
    (fun _ => (integrable_dirac (by simp)).smul_measure_nnreal)]
  simp [integral_smul_nnreal_measure, NNReal.smul_def]

end

/-! ## Measures retaining the unit index -/

/-- Pooled population measure `P = (1/n) ∑ᵢ (δᵢ × Pᵢ)` on tagged records `Fin n × Z`. -/
def pooledMeasure (P : Fin n → Measure Z) : Measure (Fin n × Z) :=
  (n : ℝ≥0)⁻¹ • ∑ i : Fin n, (Measure.dirac i).prod (P i)

/-- Unweighted empirical measure `ℙₙ = (1/n) ∑ᵢ δ_{(i, sample i)}` on tagged records `Fin n × Z`. -/
def empiricalMeasure (sample : Fin n → Z) : Measure (Fin n × Z) :=
  (n : ℝ≥0)⁻¹ • ∑ i : Fin n, Measure.dirac (i, sample i)

/-- Weighted empirical measure `ℙₙ* = (1/n) ∑ᵢ αᵢ δ_{(i, sample i)}` for nonnegative multipliers
`α : Fin n → ℝ≥0` (Poisson(1), Exponential(1), Multinomial(n, 1/n), or `1`). -/
def weightedEmpiricalMeasure (α : Fin n → ℝ≥0) (sample : Fin n → Z) : Measure (Fin n × Z) :=
  (n : ℝ≥0)⁻¹ • ∑ i : Fin n, (α i) • Measure.dirac (i, sample i)

@[simp]
theorem weightedEmpiricalMeasure_one (sample : Fin n → Z) :
    weightedEmpiricalMeasure (1 : Fin n → ℝ≥0) sample = empiricalMeasure sample := by
  simp [weightedEmpiricalMeasure, empiricalMeasure]

theorem pooledMeasure_isProbability (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    (hn : 0 < n) : IsProbabilityMeasure (pooledMeasure P) := by
  refine ⟨?_⟩
  have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hpos : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hprod : ∀ i : Fin n, ((Measure.dirac i).prod (P i)) Set.univ = 1 := fun _ => measure_univ
  simp [pooledMeasure, ENNReal.smul_def, ENNReal.coe_inv hpos, hprod, ENNReal.inv_mul_cancel hne]

instance instIsProbabilityPooledMeasure (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    [NeZero n] : IsProbabilityMeasure (pooledMeasure P) :=
  pooledMeasure_isProbability P (Nat.pos_of_ne_zero (NeZero.ne n))

theorem empiricalMeasure_isProbability (sample : Fin n → Z) (hn : 0 < n) :
    IsProbabilityMeasure (empiricalMeasure sample) := by
  refine ⟨?_⟩
  have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hpos : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  simp [empiricalMeasure, ENNReal.smul_def, ENNReal.coe_inv hpos, ENNReal.inv_mul_cancel hne]

instance instIsProbabilityEmpiricalMeasure (sample : Fin n → Z) [NeZero n] :
    IsProbabilityMeasure (empiricalMeasure sample) :=
  empiricalMeasure_isProbability sample (Nat.pos_of_ne_zero (NeZero.ne n))

/-- `empiricalMeasure` is measurable into the Giry measurable space `Measure (Fin n × Z)`. -/
@[fun_prop]
theorem measurable_empiricalMeasure :
    Measurable (empiricalMeasure : (Fin n → Z) → Measure (Fin n × Z)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h : (fun sample : Fin n → Z => empiricalMeasure sample s) =
      fun sample => (↑((n : ℝ≥0)⁻¹) : ℝ≥0∞) *
        ∑ i : Fin n, Measure.dirac (i, sample i) s := by
    ext sample
    simp [empiricalMeasure]
    rw [ENNReal.smul_def, smul_eq_mul]
  rw [h]
  refine Measurable.const_mul (Finset.measurable_fun_sum Finset.univ fun i _ => ?_) _
  exact (Measure.measurable_coe hs).comp
    (Measure.measurable_dirac.comp (measurable_const.prodMk (measurable_pi_apply i)))

def sbSet (Z : Type*) [MeasurableSpace Z] [StandardBorelSpace Z] : Set ℝ :=
  (MeasureTheory.exists_subset_real_measurableEquiv Z).choose

theorem measurableSet_sbSet (Z : Type*) [MeasurableSpace Z] [StandardBorelSpace Z] :
    MeasurableSet (sbSet Z) :=
  (MeasureTheory.exists_subset_real_measurableEquiv Z).choose_spec.1

def sbEquiv (Z : Type*) [MeasurableSpace Z] [StandardBorelSpace Z] : Z ≃ᵐ sbSet Z :=
  (MeasureTheory.exists_subset_real_measurableEquiv Z).choose_spec.2.some

def sbEncode {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] (z : Z) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (sbEquiv Z z).1)

theorem measurable_sbEncode {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] :
    Measurable (sbEncode (Z := Z)) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_subtype_coe.comp (sbEquiv Z).measurable))

def sbDecodeReal {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (x : ℝ) : Z := by
  classical
  exact if hx : x ∈ sbSet Z then (sbEquiv Z).symm ⟨x, hx⟩ else Classical.arbitrary Z

theorem measurable_sbDecodeReal {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] : Measurable (sbDecodeReal (Z := Z)) := by
  classical
  intro A hA
  have himg : MeasurableSet (((↑) : sbSet Z → ℝ) '' ((sbEquiv Z).symm ⁻¹' A)) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_sbSet Z)).measurableSet_image.mpr
      ((sbEquiv Z).symm.measurable hA)
  by_cases hz : Classical.arbitrary Z ∈ A
  · have heq : sbDecodeReal ⁻¹' A =
        (((↑) : sbSet Z → ℝ) '' ((sbEquiv Z).symm ⁻¹' A)) ∪ (sbSet Z)ᶜ := by
      ext x
      simp only [Set.mem_preimage, sbDecodeReal, Set.mem_union, Set.mem_image,
        Set.mem_compl_iff, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x ∈ sbSet Z <;> simp [hx, hz]
    rw [heq]
    exact himg.union (measurableSet_sbSet Z).compl
  · have heq : sbDecodeReal ⁻¹' A =
        (((↑) : sbSet Z → ℝ) '' ((sbEquiv Z).symm ⁻¹' A)) := by
      ext x
      simp only [Set.mem_preimage, sbDecodeReal, Set.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x ∈ sbSet Z <;> simp [hx, hz]
    rw [heq]
    exact himg

def sbDecode {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (y : ℝ≥0∞) : Z :=
  sbDecodeReal (Real.log y.toReal)

theorem measurable_sbDecode {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] : Measurable (sbDecode (Z := Z)) :=
  measurable_sbDecodeReal.comp (Real.measurable_log.comp ENNReal.measurable_toReal)

theorem sbDecode_sbEncode {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] (z : Z) : sbDecode (sbEncode z) = z := by
  classical
  simp only [sbDecode, sbEncode, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp,
    sbDecodeReal, (sbEquiv Z z).2, ↓reduceDIte, Subtype.coe_eta, MeasurableEquiv.symm_apply_apply]

/-- Constructive Giry-measurable left-inverse of `empiricalMeasure` on tagged records `Fin n × Z`
for any standard Borel space `Z`. -/
def untagEmpirical [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure (Fin n × Z)) : Fin n → Z :=
  fun i => sbDecode ((n : ℝ≥0∞) *
    ∫⁻ w, (Prod.fst ⁻¹' ({i} : Set (Fin n))).indicator (fun w => sbEncode w.2) w ∂μ)

@[fun_prop]
theorem measurable_untagEmpirical [StandardBorelSpace Z] [Nonempty Z] :
    Measurable (untagEmpirical (n := n) (Z := Z)) := by
  refine Measurable.of_eval fun i => ?_
  refine measurable_sbDecode.comp (Measurable.const_mul (Measure.measurable_lintegral ?_) _)
  exact (measurable_sbEncode.comp measurable_snd).indicator
    ((measurableSet_singleton i).preimage measurable_fst)

@[simp]
theorem untagEmpirical_empiricalMeasure [StandardBorelSpace Z] [Nonempty Z]
    (sample : Fin n → Z) :
    untagEmpirical (empiricalMeasure sample) = sample := by
  funext i
  have hn : 0 < n := i.pos
  have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hpos : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  let g : Fin n × Z → ℝ≥0∞ :=
    (Prod.fst ⁻¹' ({i} : Set (Fin n))).indicator (fun w => sbEncode w.2)
  have hg : Measurable g :=
    (measurable_sbEncode.comp measurable_snd).indicator
      ((measurableSet_singleton i).preimage measurable_fst)
  have hlin : (∫⁻ w, g w ∂empiricalMeasure sample) =
      (n : ℝ≥0∞)⁻¹ * sbEncode (sample i) := by
    unfold empiricalMeasure
    rw [lintegral_smul_measure, lintegral_finsetSum_measure, ENNReal.smul_def, smul_eq_mul]
    congr 1
    · rw [ENNReal.coe_inv hpos, ENNReal.coe_natCast]
    · rw [Finset.sum_eq_single i]
      · rw [lintegral_dirac' _ hg]
        simp [g]
      · intro j _ hji
        rw [lintegral_dirac' _ hg]
        simp [g, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  show sbDecode ((n : ℝ≥0∞) * ∫⁻ w, g w ∂empiricalMeasure sample) = sample i
  rw [hlin, ← mul_assoc,
    ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top n), one_mul, sbDecode_sbEncode]

end Measures

section Averages

variable {n : ℕ} {Z W : Type*}

/-- Lift a unit-invariant function `g : Z → W` to a unit-indexed family `Fin n → Z → W`. -/
def repeatUnits (n : ℕ) (g : Z → W) : Fin n → Z → W :=
  fun _ z => g z

@[simp]
theorem repeatUnits_apply (g : Z → W) (i : Fin n) (z : Z) :
    repeatUnits n g i z = g z := rfl

/-- Real-valued event indicator `𝟏{p}`, defined classically so reader statements never require
`[Decidable p]` synthesis on existential or analytic propositions. -/
def indEvent (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

@[simp]
theorem indEvent_eq_ite (p : Prop) [Decidable p] :
    indEvent p = if p then (1 : ℝ) else 0 := by
  unfold indEvent
  by_cases hp : p <;> simp [hp]

/-- `𝟏{p}` denotes the real-valued event indicator `1` if `p` holds and `0` otherwise. -/
scoped notation "𝟏{" p "}" => ReaderMeasures.indEvent p

/-- `u ⊗ v` denotes the vector outer product `Matrix.vecMulVec u v`. -/
scoped infixl:70 " ⊗ " => Matrix.vecMulVec

/-- Polymorphic pooled expectation `(1/n) ∑ᵢ ∫ fᵢ(z) dPᵢ(z)` for scalar, vector, or matrix `W`. -/
def pooledAvg [MeasurableSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : Fin n → Measure Z) (f : Fin n → Z → W) : W :=
  (1 / (n : ℝ)) • ∑ i : Fin n, ∫ z, f i z ∂P i

/-- Polymorphic unweighted empirical average `(1/n) ∑ᵢ fᵢ(sampleᵢ)` for scalar, vector, or matrix `W`. -/
def empAvg [AddCommMonoid W] [Module ℝ W]
    (sample : Fin n → Z) (f : Fin n → Z → W) : W :=
  (1 / (n : ℝ)) • ∑ i : Fin n, f i (sample i)

/-- Polymorphic multiplier-weighted empirical average `(1/n) ∑ᵢ αᵢ • fᵢ(sampleᵢ)`. -/
def weightedEmpAvg [AddCommMonoid W] [Module ℝ W]
    (α : Fin n → ℝ) (sample : Fin n → Z) (f : Fin n → Z → W) : W :=
  (1 / (n : ℝ)) • ∑ i : Fin n, α i • f i (sample i)

@[simp]
theorem weightedEmpAvg_one [AddCommMonoid W] [Module ℝ W]
    (sample : Fin n → Z) (f : Fin n → Z → W) :
    weightedEmpAvg (1 : Fin n → ℝ) sample f = empAvg sample f := by
  simp [weightedEmpAvg, empAvg]

theorem weightedEmpAvg_eq_empAvg_smul [AddCommMonoid W] [Module ℝ W]
    (α : Fin n → ℝ) (sample : Fin n → Z) (f : Fin n → Z → W) :
    weightedEmpAvg α sample f = empAvg sample (fun i z => α i • f i z) := rfl

theorem empAvg_real (sample : Fin n → Z) (f : Fin n → Z → ℝ) :
    empAvg sample f = (∑ i : Fin n, f i (sample i)) / (n : ℝ) := by
  rw [empAvg, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm]

theorem pooledAvg_real [MeasurableSpace Z] (P : Fin n → Measure Z) (f : Fin n → Z → ℝ) :
    pooledAvg P f = (∑ i : Fin n, ∫ z, f i z ∂P i) / (n : ℝ) := by
  rw [pooledAvg, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm]

theorem integral_empiricalMeasure [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (sample : Fin n → Z) (f : Fin n × Z → W) :
    (∫ z, f z ∂empiricalMeasure sample) = empAvg sample (fun i z => f (i, z)) := by
  unfold empiricalMeasure empAvg
  rw [integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [NNReal.smul_def, one_div]

theorem integral_weightedEmpiricalMeasure [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (α : Fin n → ℝ≥0) (sample : Fin n → Z) (f : Fin n × Z → W) :
    (∫ z, f z ∂weightedEmpiricalMeasure α sample) =
      weightedEmpAvg (fun i => (α i : ℝ)) sample (fun i z => f (i, z)) := by
  unfold weightedEmpiricalMeasure weightedEmpAvg
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure
    (fun i _ => (integrable_dirac (by simp)).smul_measure_nnreal)]
  simp [NNReal.smul_def, integral_smul_nnreal_measure, one_div]

/-- Explicit Euclidean `ℓ₂` norm on `Fin d → ℝ`, avoiding Mathlib's default `ℓ_∞` `Pi.norm`. -/
def l2Norm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, (v j) ^ 2)

/-- `‖v‖₂` denotes the Euclidean `ℓ₂` norm on `Fin d → ℝ`. -/
scoped notation "‖" v "‖₂" => ReaderMeasures.l2Norm v

theorem l2Norm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

theorem l2Norm_sq {d : ℕ} (v : Fin d → ℝ) : l2Norm v ^ 2 = ∑ j : Fin d, (v j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem dotProduct_self_eq_l2Norm_sq {d : ℕ} (v : Fin d → ℝ) :
    v ⬝ᵥ v = l2Norm v ^ 2 := by
  rw [l2Norm_sq, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => (sq _).symm

end Averages

end ReaderMeasures
