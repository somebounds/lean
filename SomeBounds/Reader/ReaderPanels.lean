/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-! # Potential outcomes on integer dates and feature classes

For new statements use `PotentialPanel Ω Regime` to relate observed outcomes to the
potential outcomes under the assigned regime. Put `ω` last, as in `Y₀ t ω` or
`Y₀ i t ω` when an explicit unit index is needed. Then `Y₀ t` is a random variable
on the unit space, ready for `P[Y₀ t]`.

Write two-way fixed effects, autoregressions, interactive fixed effects and assignment
equations directly as formulas. For example, in `Y₀ t ω = lam t + η ω + ε t ω`,
`lam t` is common to all units. The unit effect `η ω` and shock `ε t ω` depend on the draw.
`StaticTwoWay`, `DynamicTwoWay` and `InteractiveFixedEffects` remain as legacy proof helpers.

* `⟦a, b⟧` (`Finset.Icc a b`): 1-based closed integer date/index intervals.
* `Panel Ω Regime` and `Panel.NoAnticipation`: integer-date (`t : ℤ`) potential-outcome panels
  putting all treatment regimes and trajectories on equal footing (covering dynamic regimes,
  staggered adoption, and single-date block adoption at `T₀ + 1`).
* `FeatureClass V`: function class on covariate space `V` with semi-inner-product penalty `ρ`,
  eliminating phantom `[InnerProductSpace ℝ H]` type parameters from theorem signatures.
-/

@[expose] public noncomputable section

open Finset MeasureTheory

namespace ReaderPanels

/-- `⟦a, b⟧` denotes the closed finite interval `Finset.Icc a b` (e.g. `⟦(1 : ℤ), T₀ + 1⟧`). -/
scoped notation "⟦" a ", " b "⟧" => Finset.Icc a b

/-- A potential-outcome panel indexed by integer calendar dates `t : ℤ` and treatment regime
`Regime` (e.g. `ℤ → Bool` for general dynamic/staggered paths, `WithTop ℤ` for adoption cohorts,
or `Bool` for two-arm block experiments). All potential-outcome paths stand on equal footing. -/
structure Panel (Ω : Type*) (Regime : Type*) where
  D          : Ω → Regime
  Y_pot      : Regime → Ω → ℤ → ℝ
  Y_obs      : Ω → ℤ → ℝ
  consistent : ∀ ω t, Y_obs ω t = Y_pot (D ω) ω t

/-- Construct a `Panel` directly from `D` and `Y_pot`, defining observed outcomes by consistency. -/
def Panel.ofPotential {Ω Regime : Type*} (D : Ω → Regime) (Y_pot : Regime → Ω → ℤ → ℝ) :
    Panel Ω Regime where
  D := D
  Y_pot := Y_pot
  Y_obs := fun ω t => Y_pot (D ω) ω t
  consistent := fun _ _ => rfl

/-- Causal no-anticipation on dynamic treatment paths `Regime = (ℤ → Bool)`:
potential outcomes at date `t` depend only on treatment assignments up through date `t`. -/
def Panel.NoAnticipation {Ω : Type*} (P : Panel Ω (ℤ → Bool)) : Prop :=
  ∀ d d' ω t, (∀ s ≤ t, d s = d' s) → P.Y_pot d ω t = P.Y_pot d' ω t

/-- Block-adoption path starting at date `t₁`: untreated (`false`) strictly before `t₁`, and
equal to `a` from `t₁` onward. -/
def adoptFrom (t₁ : ℤ) (a : Bool) : ℤ → Bool :=
  fun t => a && decide (t₁ ≤ t)

@[simp]
theorem adoptFrom_false (t₁ : ℤ) : adoptFrom t₁ false = fun _ => false := rfl

theorem adoptFrom_eq_false_of_lt {t₁ t : ℤ} (ht : t < t₁) (a : Bool) :
    adoptFrom t₁ a t = false := by
  simp [adoptFrom, not_le.mpr ht]

/-- Never-treated trajectory `Y_{i,t}(0)` of a dynamic panel. -/
def Panel.Y₀ {Ω : Type*} (P : Panel Ω (ℤ → Bool)) : Ω → ℤ → ℝ :=
  P.Y_pot (fun _ => false)

/-- Adopted-at-`(T₀ + 1)` trajectory `Y_{i,t}(1)` of a dynamic panel. -/
def Panel.Y₁ {Ω : Type*} (P : Panel Ω (ℤ → Bool)) (T₀ : ℤ) : Ω → ℤ → ℝ :=
  P.Y_pot (adoptFrom (T₀ + 1) true)

/-- Under panel `NoAnticipation`, adopting at `T₀ + 1` leaves all periods `t ≤ T₀` unchanged. -/
theorem Panel.noAnticipation_pre {Ω : Type*} (P : Panel Ω (ℤ → Bool))
    (hna : P.NoAnticipation) (T₀ : ℤ) (ω : Ω) {t : ℤ} (ht : t ≤ T₀) :
    P.Y₁ T₀ ω t = P.Y₀ ω t := by
  apply hna
  intro s hs
  exact adoptFrom_eq_false_of_lt (lt_of_le_of_lt (hs.trans ht) (lt_add_one T₀)) true

/-- Under block adoption at `T₀ + 1` (`P.D ω = adoptFrom (T₀ + 1) (d_unit ω)`), panel consistency
gives the familiar linear combination `Y_{i,t} = D_i Y_{i,t}(1) + (1 - D_i) Y_{i,t}(0)` at every `t`. -/
theorem Panel.consistent_block {Ω : Type*} (P : Panel Ω (ℤ → Bool)) (T₀ : ℤ)
    (d_unit : Ω → Bool) (hD : ∀ ω, P.D ω = adoptFrom (T₀ + 1) (d_unit ω)) (ω : Ω) (t : ℤ) :
    let D : ℝ := if d_unit ω then 1 else 0
    P.Y_obs ω t = D * P.Y₁ T₀ ω t + (1 - D) * P.Y₀ ω t := by
  rw [P.consistent ω t, hD ω]
  cases h : d_unit ω <;> simp [Panel.Y₀, Panel.Y₁]

/-- Restrict a `ℤ`-indexed trajectory to pre-treatment dates `1, …, T₀`. -/
def preWindow (T₀ : ℕ) (g : ℤ → ℝ) : Set.Icc (1 : ℤ) T₀ → ℝ :=
  fun t => g t.1

/-- Evaluate a `ℤ`-indexed trajectory at post-treatment date `T₀ + 1`. -/
def postPeriod (T₀ : ℕ) (g : ℤ → ℝ) : ℝ :=
  g ((T₀ : ℤ) + 1)

theorem Panel.preWindow_noAnticipation {Ω : Type*} (P : Panel Ω (ℤ → Bool))
    (hna : P.NoAnticipation) (T₀ : ℕ) :
    (fun ω => preWindow T₀ (P.Y₁ T₀ ω)) = (fun ω => preWindow T₀ (P.Y₀ ω)) := by
  funext ω t
  exact P.noAnticipation_pre hna T₀ ω t.2.2

/-! ## Potential outcomes with the unit draw last -/

/-- At each date the observed outcome equals the potential outcome under the assigned regime. -/
structure PotentialPanel (Ω : Type*) (Regime : Type*) where
  D : Ω → Regime
  Y_pot : Regime → ℤ → Ω → ℝ
  Y_obs : ℤ → Ω → ℝ
  consistent : ∀ t ω, Y_obs t ω = Y_pot (D ω) t ω

namespace PotentialPanel

variable {Ω Regime : Type*}

/-- Use the same outcomes in proofs written for the original `Panel` interface. -/
def toPanel (A : PotentialPanel Ω Regime) : Panel Ω Regime where
  D := A.D
  Y_pot := fun d ω t => A.Y_pot d t ω
  Y_obs := fun ω t => A.Y_obs t ω
  consistent := fun ω t => A.consistent t ω

variable (A : PotentialPanel Ω (ℤ → Bool))

/-- Regimes agreeing through date `t` give the same outcome at `t`. -/
def NoAnticipation : Prop :=
  ∀ d d' t ω, (∀ s ≤ t, d s = d' s) → A.Y_pot d t ω = A.Y_pot d' t ω

/-- Outcome under no treatment. -/
def Y₀ : ℤ → Ω → ℝ := A.Y_pot (fun _ => false)

/-- Outcome under treatment starting at `T₀ + 1`. -/
def Y₁ (T₀ : ℤ) : ℤ → Ω → ℝ := A.Y_pot (adoptFrom (T₀ + 1) true)

theorem noAnticipation_pre (hna : A.NoAnticipation) {T₀ t : ℤ} (ht : t ≤ T₀) :
    A.Y₁ T₀ t = A.Y₀ t := by
  funext ω
  exact A.toPanel.noAnticipation_pre (fun d d' w s => hna d d' s w) T₀ ω ht

theorem consistent_block (T₀ : ℤ) (d : Ω → Bool)
    (hD : ∀ ω, A.D ω = adoptFrom (T₀ + 1) (d ω)) (t : ℤ) (ω : Ω) :
    let D : ℝ := if d ω then 1 else 0
    A.Y_obs t ω = D * A.Y₁ T₀ t ω + (1 - D) * A.Y₀ t ω :=
  A.toPanel.consistent_block T₀ d hD ω t

end PotentialPanel

/-! ## Legacy fixed-effects helpers for proofs -/

/-- Interactive fixed effects with `d` factors and `K` autoregressive lags on integer dates:
`Y_t = λ_t + ψ_t ⬝ᵥ η + ∑_{k=1}^K β_{t,k} Y_{t-k} + ε_t`.
When `K = 0`, `⟦(1 : ℤ), 0⟧` is empty so the lag sum vanishes automatically. -/
structure InteractiveFixedEffects (Ω : Type*) (d K : ℕ) where
  lam : ℤ → ℝ
  ψ   : ℤ → (Fin d → ℝ)
  β   : ℤ → ℤ → ℝ
  η   : Ω → (Fin d → ℝ)
  ε   : Ω → ℤ → ℝ

/-- Right-hand side `λ_t + ψ_t ⬝ᵥ η_i + ∑_{k=1}^K β_{t,k} Y_{i,t-k} + ε_{i,t}` at unit `ω` and date `t`. -/
def InteractiveFixedEffects.rhs {Ω : Type*} {d K : ℕ}
    (M : InteractiveFixedEffects Ω d K) (Y : Ω → ℤ → ℝ) (ω : Ω) (t : ℤ) : ℝ :=
  M.lam t + M.ψ t ⬝ᵥ M.η ω + (∑ k ∈ ⟦(1 : ℤ), K⟧, M.β t k * Y ω (t - k)) + M.ε ω t

/-- Almost-sure satisfaction of the interactive-fixed-effects recursion on date set `𝒯`. -/
def InteractiveFixedEffects.EquationOn {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ}
    (M : InteractiveFixedEffects Ω d K) (μ : Measure Ω) (𝒯 : Set ℤ) (Y : Ω → ℤ → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ∈ 𝒯, Y ω t = M.rhs Y ω t

/-- Pointwise satisfaction of the interactive-fixed-effects recursion on date set `𝒯`. -/
def InteractiveFixedEffects.PointwiseOn {Ω : Type*} {d K : ℕ}
    (M : InteractiveFixedEffects Ω d K) (𝒯 : Set ℤ) (Y : Ω → ℤ → ℝ) : Prop :=
  ∀ ω, ∀ t ∈ 𝒯, Y ω t = M.rhs Y ω t

/-- Scalar dynamic two-way model (`Y_t = λ_t + ψ * η + ∑_{k=1}^K β_{t,k} Y_{t-k} + ε_t`), keeping
unit heterogeneity `η : Ω → ℝ` and loading `ψ : ℝ` genuinely scalar (no `Fin 1 → ℝ` wrapping). -/
structure DynamicTwoWay (Ω : Type*) (K : ℕ) where
  lam : ℤ → ℝ
  ψ   : ℝ
  β   : ℤ → ℤ → ℝ
  η   : Ω → ℝ
  ε   : Ω → ℤ → ℝ

def DynamicTwoWay.rhs {Ω : Type*} {K : ℕ}
    (M : DynamicTwoWay Ω K) (Y : Ω → ℤ → ℝ) (ω : Ω) (t : ℤ) : ℝ :=
  M.lam t + M.ψ * M.η ω + (∑ k ∈ ⟦(1 : ℤ), K⟧, M.β t k * Y ω (t - k)) + M.ε ω t

def DynamicTwoWay.toIFE {Ω : Type*} {K : ℕ} (M : DynamicTwoWay Ω K) :
    InteractiveFixedEffects Ω 1 K where
  lam := M.lam
  ψ := fun _ _ => M.ψ
  β := M.β
  η := fun ω _ => M.η ω
  ε := M.ε

@[simp]
theorem DynamicTwoWay.toIFE_rhs {Ω : Type*} {K : ℕ}
    (M : DynamicTwoWay Ω K) (Y : Ω → ℤ → ℝ) (ω : Ω) (t : ℤ) :
    M.toIFE.rhs Y ω t = M.rhs Y ω t := by
  simp [InteractiveFixedEffects.rhs, DynamicTwoWay.toIFE, DynamicTwoWay.rhs, dotProduct]

/-- Scalar static additive two-way fixed-effects model (`Y_t = λ_t + η + ε_t`). -/
structure StaticTwoWay (Ω : Type*) where
  lam : ℤ → ℝ
  η   : Ω → ℝ
  ε   : Ω → ℤ → ℝ

def StaticTwoWay.rhs {Ω : Type*} (M : StaticTwoWay Ω) (ω : Ω) (t : ℤ) : ℝ :=
  M.lam t + M.η ω + M.ε ω t

def StaticTwoWay.toIFE {Ω : Type*} (M : StaticTwoWay Ω) :
    InteractiveFixedEffects Ω 1 0 where
  lam := M.lam
  ψ := fun _ _ => 1
  β := 0
  η := fun ω _ => M.η ω
  ε := M.ε

@[simp]
theorem StaticTwoWay.toIFE_rhs {Ω : Type*}
    (M : StaticTwoWay Ω) (Y : Ω → ℤ → ℝ) (ω : Ω) (t : ℤ) :
    M.toIFE.rhs Y ω t = M.rhs ω t := by
  simp [InteractiveFixedEffects.rhs, StaticTwoWay.toIFE, StaticTwoWay.rhs, dotProduct]

/-- Dynamic two-way model inside `InteractiveFixedEffects Ω 1 K`. -/
def InteractiveFixedEffects.twoWay {Ω : Type*} (K : ℕ)
    (lam : ℤ → ℝ) (ψ : ℝ) (β : ℤ → ℤ → ℝ) (η : Ω → ℝ) (ε : Ω → ℤ → ℝ) :
    InteractiveFixedEffects Ω 1 K :=
  (DynamicTwoWay.mk lam ψ β η ε).toIFE

/-- Static additive two-way fixed-effects model inside `InteractiveFixedEffects Ω 1 0`. -/
def InteractiveFixedEffects.staticTwoWay {Ω : Type*}
    (lam : ℤ → ℝ) (η : Ω → ℝ) (ε : Ω → ℤ → ℝ) :
    InteractiveFixedEffects Ω 1 0 :=
  (StaticTwoWay.mk lam η ε).toIFE

/-- Pure autoregressive `AR(K)` panel without unit fixed effects (`d = 0`):
`Y_t = λ_t + ∑_{k=1}^K β_{t,k} Y_{t-k} + ε_t`. -/
def InteractiveFixedEffects.arPanel {Ω : Type*} (K : ℕ)
    (lam : ℤ → ℝ) (β : ℤ → ℤ → ℝ) (ε : Ω → ℤ → ℝ) :
    InteractiveFixedEffects Ω 0 K where
  lam := lam
  ψ := 0
  β := β
  η := 0
  ε := ε

@[simp]
theorem InteractiveFixedEffects.twoWay_rhs {Ω : Type*} (K : ℕ)
    (lam : ℤ → ℝ) (ψ : ℝ) (β : ℤ → ℤ → ℝ) (η : Ω → ℝ) (ε : Ω → ℤ → ℝ)
    (Y : Ω → ℤ → ℝ) (ω : Ω) (t : ℤ) :
    (InteractiveFixedEffects.twoWay K lam ψ β η ε).rhs Y ω t =
      lam t + ψ * η ω + (∑ k ∈ ⟦(1 : ℤ), K⟧, β t k * Y ω (t - k)) + ε ω t := by
  simp [InteractiveFixedEffects.twoWay, DynamicTwoWay.rhs]

@[simp]
theorem InteractiveFixedEffects.staticTwoWay_rhs {Ω : Type*}
    (lam : ℤ → ℝ) (η : Ω → ℝ) (ε : Ω → ℤ → ℝ) (Y : Ω → ℤ → ℝ) (ω : Ω) (t : ℤ) :
    (InteractiveFixedEffects.staticTwoWay lam η ε).rhs Y ω t = lam t + η ω + ε ω t := by
  simp [InteractiveFixedEffects.staticTwoWay, StaticTwoWay.rhs]

@[simp]
theorem InteractiveFixedEffects.arPanel_rhs {Ω : Type*} (K : ℕ)
    (lam : ℤ → ℝ) (β : ℤ → ℤ → ℝ) (ε : Ω → ℤ → ℝ) (Y : Ω → ℤ → ℝ) (ω : Ω) (t : ℤ) :
    (InteractiveFixedEffects.arPanel K lam β ε).rhs Y ω t =
      lam t + (∑ k ∈ ⟦(1 : ℤ), K⟧, β t k * Y ω (t - k)) + ε ω t := by
  simp [InteractiveFixedEffects.rhs, InteractiveFixedEffects.arPanel, dotProduct]

/-! ## Covariate-level feature classes without phantom Hilbert spaces -/

/-- A linear balancing class on covariate space `V`, carrying a subspace of functions `V → ℝ`
and a symmetric positive-semidefinite penalty bilinear form `penaltyInner` (inducing seminorm
`ρ f = √⟨f, f⟩_ρ`), with zero phantom `[InnerProductSpace ℝ H]` universe parameters. -/
structure FeatureClass (V : Type*) where
  carrier      : Submodule ℝ (V → ℝ)
  penaltyInner : (V → ℝ) → (V → ℝ) → ℝ
  symm         : ∀ f g, penaltyInner f g = penaltyInner g f
  nonneg       : ∀ f, 0 ≤ penaltyInner f f

instance {V : Type*} : Membership (V → ℝ) (FeatureClass V) where
  mem cls f := f ∈ cls.carrier

/-- Penalty seminorm `ρ(f) := √⟨f, f⟩_ρ` of a `FeatureClass`. -/
def FeatureClass.ρ {V : Type*} (cls : FeatureClass V) (f : V → ℝ) : ℝ :=
  Real.sqrt (cls.penaltyInner f f)

theorem FeatureClass.ρ_sq {V : Type*} (cls : FeatureClass V) (f : V → ℝ) :
    cls.ρ f ^ 2 = cls.penaltyInner f f :=
  Real.sq_sqrt (cls.nonneg f)

end ReaderPanels
