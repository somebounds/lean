/-
Copyright (c) 2026 SomeBounds Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
import Mathlib
import SomeBounds.Concentration.UnequalRowSymmetrization
import SomeBounds.Stochastic.StoppedClockChaining
import SomeBounds.Interfaces.Symmetrizable

/-!
# Slice-wise conditional symmetrization (`CondSymmetrizable`)

This extension of `SomeBounds.Symmetrizable` covers panel processes with
peer or aggregate feedback and assignments made in waves.

## Why slice-wise `CondSymmetrizable` instead of a full-horizon sign-prefix `RefTree`

1. **Full-horizon sign trees break fixed-law Ledoux–Talagrand contraction**: when future
   histories `H_{i, s+1}(ε_{≤ s})` branch on earlier signs, 1-coordinate Lipschitz
   contraction fails under a fixed tree distribution `𝔼_Z 𝔼_ε` (requiring worst-case
   `sup_z` over all deterministic trees, which destroys pathwise `L₂(m̂)` localization).
2. **Across time vs. within a wave**:
   - Across calendar steps `s = 0, …, k`, peer and aggregate feedback (`H_{1:n, s+1}`
     depending arbitrarily on prior jumps) is handled by filtration conditioning and
     `StoppedClockChaining` / `HilbertMartingaleFreedman`.
   - Within step `s` given `𝒢 = ℱ_{s-}`, all wave-`s` histories `H_{1:n, s}` are already
     **`𝒢`-measurable (frozen)**, while the cross-sectional assignment `U_s : Ω → Fin n → R`
     may be design-coupled across units `i = 1, …, n`.
3. The conditional law is a joint kernel. Its first marginal is the observed
   wave law. The other coordinate may use extra randomness.
4. The exponential bound on realized sums of squares below is uniform in the
   exponential parameter. It holds for fixed quotas. Separate random clocks
   alone do not give such a bound at their expected number of jumps.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Set unitInterval
open scoped BigOperators ENNReal NNReal

namespace SomeBounds.Symmetrizable

/-! ## 1. Kernel-witnessed step laws -/

/-- Witnesses that `κ : Ω → Measure α` is a regular conditional probability distribution
for `X : Ω → α` given a sub-`σ`-algebra `𝒢 ≤ m₀`, tested by set integration against every
`𝒢`-measurable event `t` (cf. `SomeBounds.Decoupling.Tangent.Draw`). -/
structure StepKernel {Ω α : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace α]
    (P : Measure Ω) (𝒢 : MeasurableSpace Ω) (_h𝒢 : 𝒢 ≤ m₀)
    (X : Ω → α) (κ : Ω → Measure α) : Prop where
  prob : ∀ ω, IsProbabilityMeasure (κ ω)
  meas_apply : ∀ {A : Set α}, MeasurableSet A → Measurable[𝒢] (fun ω => κ ω A)
  law : ∀ {A : Set α} {t : Set Ω}, MeasurableSet A → MeasurableSet[𝒢] t →
    (∫⁻ ω in t, κ ω A ∂P) = P (t ∩ X ⁻¹' A)

/-- Standard Borel existence of a `StepKernel` via `ProbabilityTheory.condDistrib`,
matching `SomeBounds.Decoupling.Tangent.exists_draw`. -/
theorem exists_stepKernel {Ω α : Type*} {m₀ : MeasurableSpace Ω} [mα : MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m₀)
    {X : Ω → α} (hX : Measurable[m₀] X) :
    ∃ κ : Ω → Measure α, StepKernel P 𝒢 h𝒢 X κ := by
  let K : @Kernel Ω α 𝒢 mα := condDistrib X id P
  have hK : IsMarkovKernel K := by unfold K; infer_instance
  obtain ⟨F, hF, hmap⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨fun ω => K ω, ⟨fun ω => hK.isProbabilityMeasure ω, ?_, ?_⟩⟩
  · intro A hA
    have hp : (fun ω => K ω A) =
        (fun ω => (volume : Measure I) (F ω ⁻¹' A)) := by
      funext ω
      rw [← hmap, Measure.map_apply hF.of_uncurry_left hA]
    rw [hp]
    exact measurable_measure_prodMk_left (ν := (volume : Measure I)) (hF hA)
  · intro A t hA ht
    exact setLIntegral_preimage_condDistrib (mα := m₀) (mβ := 𝒢) (X := id) (μ := P) (Y := X)
      (show Measurable[m₀, 𝒢] (id : Ω → Ω) from fun _ h => h𝒢 _ h)
      (hX.aemeasurable (μ := P)) hA ht

/-! ## 2. `CondSymmetrizable`: fiberwise flat `Symmetrizable` on frozen covariates -/

/-- A wave and a reference draw on the same fiber. -/
abbrev WavePair (n : ℕ) (R : Type*) := (Fin n → R) × (Fin n → R)

/-- A joint kernel given the past. Its first marginal realizes the wave.
The reference need not be a function of the observed wave. -/
structure CondSymmetrizable {Ω R : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace R]
    (P : Measure Ω) (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ m₀)
    {n : ℕ} (U : Ω → Fin n → R)
    (κ : Ω → Measure (WavePair n R))
    (Φ : (ℝ → ℝ) → Prop)
    (CenterOk : Ω → (Fin n → WavePair n R → ℝ) → Prop)
    (c_S c_V : ℝ) : Prop where
  prob : ∀ ω, IsProbabilityMeasure (κ ω)
  meas_apply : ∀ {B : Set (WavePair n R)}, MeasurableSet B → Measurable[𝒢] (fun ω => κ ω B)
  step : StepKernel P 𝒢 h𝒢 U (fun ω => (κ ω).map Prod.fst)
  fiber : ∀ ω,
    Symmetrizable (κ ω) (fun i (x : WavePair n R) => x.1 i) (fun i (z : WavePair n R) => z.2 i)
      Φ (CenterOk ω) c_S c_V

/-- On every history fiber `ω`, unit-averaged reference and conditional wave laws match. -/
theorem CondSymmetrizable.fiber_averageLaw_ref_eq
    {Ω R : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace R]
    {P : Measure Ω} {𝒢 : MeasurableSpace Ω} {h𝒢 : 𝒢 ≤ m₀}
    {n : ℕ} {U : Ω → Fin n → R} {κ : Ω → Measure (WavePair n R)}
    {Φ : (ℝ → ℝ) → Prop} {CenterOk : Ω → (Fin n → WavePair n R → ℝ) → Prop}
    {c_S c_V : ℝ}
    (h : CondSymmetrizable P 𝒢 h𝒢 U κ Φ CenterOk c_S c_V) (ω : Ω) :
    ReaderMeasures.averageLaw (fun i => Measure.map (fun z : WavePair n R => z.2 i) (κ ω)) =
      ReaderMeasures.averageLaw (fun i => Measure.map (fun x : WavePair n R => x.1 i) (κ ω)) :=
  (h.fiber ω).averageLaw_ref_eq

/-- Fiberwise conditional symmetrization at **frozen** `𝒢`-adapted histories `H i ω`:
because `H : Fin n → Ω → X` is evaluated at the base history `ω` outside the fiber integral
over `κ ω`, the covariate profile `i ↦ H i ω` does not branch on hypercube signs `b`, so
standard flat Ledoux–Talagrand Lipschitz contraction applies inside every fiber `ω`. -/
theorem CondSymmetrizable.fiber_symmetrize_frozen
    {Ω X R : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace R]
    {P : Measure Ω} {𝒢 : MeasurableSpace Ω} {h𝒢 : 𝒢 ≤ m₀}
    {n k : ℕ} [NeZero k] {U : Ω → Fin n → R} {κ : Ω → Measure (WavePair n R)}
    {Φ : (ℝ → ℝ) → Prop} {CenterOk : Ω → (Fin n → WavePair n R → ℝ) → Prop}
    {c_S c_V : ℝ}
    (h : CondSymmetrizable P 𝒢 h𝒢 U κ Φ CenterOk c_S c_V)
    (H : Fin n → Ω → X)
    {φ : ℝ → ℝ} (hφ : Φ φ)
    (ψ : Fin k → Fin n → X → R → ℝ)
    (c : Ω → Fin k → Fin n → WavePair n R → ℝ)
    (ω : Ω)
    (hψm : ∀ j i, Measurable (ψ j i (H i ω)))
    (hψi : ∀ j i, Integrable (fun x : WavePair n R => ψ j i (H i ω) (x.1 i)) (κ ω))
    (hcOk : ∀ j, CenterOk ω (c ω j))
    (hcm : ∀ j i, Measurable (c ω j i))
    (hci : ∀ j i, Integrable (c ω j i) (κ ω)) :
    let ψ_ω : Fin k → Fin n → R → ℝ := fun j i r => ψ j i (H i ω) r
    (∫⁻ x, ENNReal.ofReal (φ (max (⨆ j, (empAvg (fun i (y : WavePair n R) => y.1 i) (ψ_ω j) x -
        popAvg (κ ω) (fun i (y : WavePair n R) => y.1 i) (ψ_ω j))) 0)) ∂κ ω) ≤
      (∑ b, ∫⁻ x, ENNReal.ofReal (φ (2 * c_S * max (⨆ j, signedEmpAvg (fun i (z : WavePair n R) => z.2 i) (ψ_ω j) (c ω j) b x) 0)) ∂κ ω) / 2 ^ n :=
  (h.fiber ω).symmetrize_pos φ hφ (fun j i r => ψ j i (H i ω) r) (c ω)
    hψm hψi hcOk hcm hci

/-- Fiberwise Rademacher quadratic identity at frozen histories `H i ω` (no conditional
independence required on the reference). -/
theorem CondSymmetrizable.fiber_rademacher_sq_eq
    {Ω X R : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace R]
    {P : Measure Ω} {𝒢 : MeasurableSpace Ω} {h𝒢 : 𝒢 ≤ m₀}
    {n : ℕ} {U : Ω → Fin n → R} {κ : Ω → Measure (WavePair n R)}
    {Φ : (ℝ → ℝ) → Prop} {CenterOk : Ω → (Fin n → WavePair n R → ℝ) → Prop}
    {c_S c_V : ℝ}
    (h : CondSymmetrizable P 𝒢 h𝒢 U κ Φ CenterOk c_S c_V)
    (H : Fin n → Ω → X) (g : Fin n → X → R → ℝ) (ω : Ω)
    (hgm : ∀ i, Measurable (g i (H i ω)))
    (hgi : ∀ i, Integrable (fun x : WavePair n R => (g i (H i ω) (x.1 i)) ^ 2) (κ ω)) :
    (∫ x, rademacherAvg
      (fun b => (∑ i : Fin n,
        UnequalRowSymmetrization.sgn (b i) * g i (H i ω) (x.2 i)) ^ 2) ∂κ ω) =
      ∑ i : Fin n, ∫ x, (g i (H i ω) (x.1 i)) ^ 2 ∂κ ω :=
  (h.fiber ω).integral_rademacher_sq_eq (fun i r => g i (H i ω) r) hgm hgi

/-! ## 3. Exact hypercube Rademacher MGF factorization and Hoeffding inequality -/

/-- Explicit Boolean hypercube split `(Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool)`. -/
def boolSuccEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cases p.1 p.2
  invFun b := (b 0, fun i => b i.succ)
  left_inv p := by
    rcases p with ⟨b0, bs⟩
    ext <;> simp
  right_inv b := by
    funext j
    refine Fin.cases ?_ ?_ j <;> simp

private theorem two_pow_mul_factorial_le (m : ℕ) :
    2 ^ m * m.factorial ≤ (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 ^ (m + 1) * (m + 1).factorial =
        (2 * m + 2) * (2 ^ m * m.factorial) := by
      rw [pow_succ, Nat.factorial_succ]
      ring
    have hfac : (2 * (m + 1)).factorial =
        (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.factorial_succ]

    rw [hstep, hfac]
    refine Nat.mul_le_mul_left (2 * m + 2) ?_
    exact le_trans ih (Nat.le_mul_of_pos_left _ (by omega))

/-- Pointwise sub-Gaussian bound `cosh x ≤ exp (x² / 2)`, proved term-by-term from power
series without relying on external calculus wrappers. -/
theorem cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hexp : HasSum (fun m : ℕ => (x ^ 2 / 2) ^ m / (m.factorial : ℝ))
      (Real.exp (x ^ 2 / 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2)
    rwa [← Real.exp_eq_exp_ℝ] at h
  refine hasSum_le (fun m => ?_) (Real.hasSum_cosh x) hexp
  have hpow : (x ^ 2 / 2) ^ m / (m.factorial : ℝ) =
      x ^ (2 * m) / ((2 ^ m * m.factorial : ℕ) : ℝ) := by
    rw [div_pow, ← pow_mul, div_div]
    push_cast
    rfl
  rw [hpow]
  have hx_nonneg : 0 ≤ x ^ (2 * m) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) m
  have hden_pos : (0 : ℝ) < ((2 ^ m * m.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos m)
  exact div_le_div_of_nonneg_left hx_nonneg hden_pos
    (by exact_mod_cast two_pow_mul_factorial_le m)

/-- Exact Rademacher MGF identity on `Fin n → Bool`:
`2⁻ⁿ ∑_b exp(∑_i sgn(b_i) v_i) = ∏_i cosh(v_i)`. -/
theorem rademacherAvg_exp_eq_prod_cosh {n : ℕ} (v : Fin n → ℝ) :
    rademacherAvg (fun b =>
      Real.exp (∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * v i)) =
      ∏ i : Fin n, Real.cosh (v i) := by
  induction n with
  | zero => simp [rademacherAvg]
  | succ n ih =>
    unfold rademacherAvg
    rw [← (boolSuccEquiv n).sum_comp]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (b0 : Bool) (bs : Fin n → Bool),
        Real.exp (∑ i : Fin (n + 1),
          UnequalRowSymmetrization.sgn (boolSuccEquiv n (b0, bs) i) * v i) =
          Real.exp (UnequalRowSymmetrization.sgn b0 * v 0) *
            Real.exp (∑ i : Fin n, UnequalRowSymmetrization.sgn (bs i) * v i.succ) := by
      intro b0 bs
      rw [Fin.sum_univ_succ, Real.exp_add]
      simp [boolSuccEquiv]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hb0 : (∑ x : Bool, Real.exp (UnequalRowSymmetrization.sgn x * v 0)) =
        2 * Real.cosh (v 0) := by
      rw [Fintype.sum_bool, Real.cosh_eq]
      simp [UnequalRowSymmetrization.sgn]
      ring
    rw [hb0, Fin.prod_univ_succ]
    unfold rademacherAvg at ih
    rw [← ih (fun i => v i.succ)]
    rw [pow_succ']
    field_simp


/-- Pointwise Rademacher Hoeffding MGF bound on `Fin n → Bool`:
`2⁻ⁿ ∑_b exp(l ∑_i sgn(b_i) v_i) ≤ exp(l² (∑_i v_i²) / 2)`. -/
theorem rademacherAvg_exp_le {n : ℕ} (l : ℝ) (v : Fin n → ℝ) :
    rademacherAvg (fun b =>
      Real.exp (l * ∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * v i)) ≤
      Real.exp (l ^ 2 * (∑ i : Fin n, (v i) ^ 2) / 2) := by
  have hlin : ∀ b : Fin n → Bool,
      l * ∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * v i =
        ∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * (l * v i) := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hlin]
  rw [rademacherAvg_exp_eq_prod_cosh]
  calc
    (∏ i : Fin n, Real.cosh (l * v i))
      ≤ ∏ i : Fin n, Real.exp ((l * v i) ^ 2 / 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) ?_
        intro i _
        exact cosh_le_exp_sq_div_two (l * v i)
    _ = Real.exp (∑ i : Fin n, (l * v i) ^ 2 / 2) := by
        rw [← Real.exp_sum]
    _ = Real.exp (l ^ 2 * (∑ i : Fin n, (v i) ^ 2) / 2) := by
        congr 1
        simp_rw [mul_pow]
        rw [← Finset.sum_div, ← Finset.mul_sum]

/-! ## 4. Dense predictable-envelope vs. small-`Δ` square-MGF hook (`StoppedClockChaining`) -/

/-- **Regime 1 (Predictable envelope / `O(1)` discrete waves)**: if `|v i| ≤ B i` where `B i`
is `𝒢`-predictable, `rademacherAvg_exp_le` yields a deterministic sub-Gaussian bound with
variance proxy `∑_i B_i²`. -/
theorem rademacherAvg_exp_le_of_envelope {n : ℕ} (l : ℝ) (v B : Fin n → ℝ)
    (hB : ∀ i, |v i| ≤ B i) :
    rademacherAvg (fun b =>
      Real.exp (l * ∑ i : Fin n, UnequalRowSymmetrization.sgn (b i) * v i)) ≤
      Real.exp (l ^ 2 * (∑ i : Fin n, (B i) ^ 2) / 2) := by
  refine (rademacherAvg_exp_le l v).trans (Real.exp_le_exp.mpr ?_)
  have hsq : ∑ i : Fin n, (v i) ^ 2 ≤ ∑ i : Fin n, (B i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs (v i)]
    exact pow_le_pow_left₀ (abs_nonneg (v i)) (hB i) 2
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (sq_nonneg l)) (by norm_num)

/-- For a probability law and measurable marks this all-parameter MGF
condition is equivalent to `∑ i, (g i (U_ref i x) - c i)^2 ≤ v` almost surely.
The pointwise bound implies the MGF inequality by integration. Conversely,
at any positive distance above v the exponential tail bound tends to zero
as the parameter tends to infinity. -/
def HasSquareMgfBound {R : Type*} [MeasurableSpace R] {n : ℕ}
    (ν : Measure (Fin n → R)) (U_ref : Fin n → (Fin n → R) → R)
    (g : Fin n → R → ℝ) (c : Fin n → ℝ) (v : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ →
    Integrable (fun x => Real.exp (θ * ∑ i : Fin n, (g i (U_ref i x) - c i) ^ 2)) ν ∧
      (∫ x, Real.exp (θ * ∑ i : Fin n, (g i (U_ref i x) - c i) ^ 2) ∂ν) ≤ Real.exp (θ * v)

/-- Fixed-quota staggered cohorts (`0 ≤ U_ref_i ≤ 1`, `∑_i U_ref_i ≤ m_s`) satisfy
`HasSquareMgfBound` automatically with `O(m_s) = O(n λ̄_s Δ)` variance proxy `M² m_s`,
even in the small-`Δ` continuous-time hazard limit. -/
theorem hasSquareMgfBound_of_quota {n : ℕ}
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (U_ref : Fin n → (Fin n → ℝ) → ℝ)
    (hU_meas : ∀ i, Measurable (U_ref i))
    (w : Fin n → ℝ) {M m_s : ℝ}
    (hw : ∀ i, |w i| ≤ M)
    (h01 : ∀ x i, 0 ≤ U_ref i x ∧ U_ref i x ≤ 1)
    (hquota : ∀ x, (∑ i : Fin n, U_ref i x) ≤ m_s) :
    HasSquareMgfBound ν U_ref (fun i r => w i * r) (fun _ => 0) (M ^ 2 * m_s) := by
  intro θ hθ
  have hpoint : ∀ x : Fin n → ℝ,
      Real.exp (θ * ∑ i : Fin n, (w i * U_ref i x - 0) ^ 2) ≤
        Real.exp (θ * (M ^ 2 * m_s)) := by
    intro x
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left ?_ hθ
    calc
      (∑ i : Fin n, (w i * U_ref i x - 0) ^ 2)
        ≤ ∑ i : Fin n, M ^ 2 * U_ref i x := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sub_zero, mul_pow]
          have hw2 : (w i) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs (w i)]
            exact pow_le_pow_left₀ (abs_nonneg (w i)) (hw i) 2
          have hu2 : (U_ref i x) ^ 2 ≤ U_ref i x := by
            rw [sq]
            exact mul_le_of_le_one_right (h01 x i).1 (h01 x i).2
          exact mul_le_mul hw2 hu2 (sq_nonneg _) (sq_nonneg M)
      _ = M ^ 2 * ∑ i : Fin n, U_ref i x := by
          rw [← Finset.mul_sum]
      _ ≤ M ^ 2 * m_s :=
          mul_le_mul_of_nonneg_left (hquota x) (sq_nonneg M)
  have hmeas : Measurable (fun x : Fin n → ℝ =>
      Real.exp (θ * ∑ i : Fin n, (w i * U_ref i x - 0) ^ 2)) := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ => ?_
    exact ((measurable_const.mul (hU_meas i)).sub measurable_const).pow_const 2
  have hint : Integrable (fun x : Fin n → ℝ =>
      Real.exp (θ * ∑ i : Fin n, (w i * U_ref i x - 0) ^ 2)) ν := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.exp (θ * (M ^ 2 * m_s))) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpoint x
  refine ⟨hint, ?_⟩
  calc
    (∫ x, Real.exp (θ * ∑ i : Fin n, (w i * U_ref i x - 0) ^ 2) ∂ν)
      ≤ ∫ _ : Fin n → ℝ, Real.exp (θ * (M ^ 2 * m_s)) ∂ν :=
        integral_mono hint (integrable_const _) hpoint
    _ = Real.exp (θ * (M ^ 2 * m_s)) := by simp

/-- Integrating `rademacherAvg_exp_le` under `HasSquareMgfBound` yields the exact fiberwise
`StoppedClockChaining.SG` exponential moment bound `exp (l² v / 2)`. -/
theorem integral_rademacherAvg_exp_le_of_squareMgfBound
    {R : Type*} [MeasurableSpace R] {n : ℕ}
    (ν : Measure (Fin n → R))
    (U_ref : Fin n → (Fin n → R) → R)
    (hU_meas : ∀ i, Measurable (U_ref i))
    (g : Fin n → R → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (c : Fin n → ℝ) {v : ℝ}
    (hsq : HasSquareMgfBound ν U_ref g c v) (l : ℝ) :
    (∫ x, rademacherAvg (fun b =>
      Real.exp (l * ∑ i : Fin n,
        UnequalRowSymmetrization.sgn (b i) * (g i (U_ref i x) - c i))) ∂ν) ≤
      Real.exp (l ^ 2 * v / 2) := by
  have hθ : 0 ≤ l ^ 2 / 2 := by positivity
  obtain ⟨hint_sq, hbound_sq⟩ := hsq (l ^ 2 / 2) hθ
  have hrad_meas : Measurable (fun x : Fin n → R =>
      rademacherAvg (fun b =>
        Real.exp (l * ∑ i : Fin n,
          UnequalRowSymmetrization.sgn (b i) * (g i (U_ref i x) - c i)))) := by
    unfold rademacherAvg
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ => ?_)
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ => ?_
    exact measurable_const.mul (((hg_meas i).comp (hU_meas i)).sub measurable_const)
  have hpoint : ∀ x : Fin n → R,
      rademacherAvg (fun b =>
        Real.exp (l * ∑ i : Fin n,
          UnequalRowSymmetrization.sgn (b i) * (g i (U_ref i x) - c i))) ≤
        Real.exp ((l ^ 2 / 2) * ∑ i : Fin n, (g i (U_ref i x) - c i) ^ 2) := by
    intro x
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      rademacherAvg_exp_le l (fun i => g i (U_ref i x) - c i)
  have hrad_nonneg : ∀ x : Fin n → R,
      0 ≤ rademacherAvg (fun b =>
        Real.exp (l * ∑ i : Fin n,
          UnequalRowSymmetrization.sgn (b i) * (g i (U_ref i x) - c i))) := by
    intro x
    unfold rademacherAvg
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hint_rad : Integrable (fun x : Fin n → R =>
      rademacherAvg (fun b =>
        Real.exp (l * ∑ i : Fin n,
          UnequalRowSymmetrization.sgn (b i) * (g i (U_ref i x) - c i)))) ν := by
    refine hint_sq.mono' hrad_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hrad_nonneg x)]
    exact hpoint x
  calc
    (∫ x, rademacherAvg (fun b =>
      Real.exp (l * ∑ i : Fin n,
        UnequalRowSymmetrization.sgn (b i) * (g i (U_ref i x) - c i))) ∂ν)
      ≤ ∫ x, Real.exp ((l ^ 2 / 2) * ∑ i : Fin n, (g i (U_ref i x) - c i) ^ 2) ∂ν :=
        integral_mono hint_rad hint_sq hpoint
    _ ≤ Real.exp ((l ^ 2 / 2) * v) := hbound_sq
    _ = Real.exp (l ^ 2 * v / 2) := by ring_nf

end SomeBounds.Symmetrizable
end
