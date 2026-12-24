/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.

`poisson_moments` is `PanelRevision.Section3LinearPoissonCount.multiplierMoments`
from the Poisson count argument in Section 3
of the idiosyncratic randomization paper,
copied verbatim apart from its name; it uses Mathlib only.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance

/-! # Poisson(1) bootstrap multipliers have mean one and variance one -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

namespace InferenceToolkit

theorem poisson_moments :
    MemLp (fun j : ℕ => (j:ℝ)) 2 (poissonMeasure 1) ∧
    (∫ j : ℕ, (j:ℝ) ∂poissonMeasure 1) = 1 ∧
    variance (fun j : ℕ => (j:ℝ)) (poissonMeasure 1) = 1 := by
  let p := fun n : ℕ => Real.exp (-1)/(n.factorial:ℝ)
  have mass : HasSum p 1 := by simpa [p] using hasSum_one_poissonMeasure 1
  have step n : p (n+1)*(n+1:ℕ) = p n := by simp [p,Nat.factorial_succ]; field_simp
  have first : HasSum (fun n : ℕ => p n*(n:ℝ)) 1 := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [sum_range_one,Nat.cast_zero,mul_zero,sub_zero,step] using mass
  have shift n : p (n+1)*((n:ℝ)+1) = p n := by simpa only [Nat.cast_succ] using step n
  have factorial : HasSum (fun n : ℕ => p n*(n:ℝ)*((n:ℝ)-1)) 1 := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero,Nat.cast_succ,shift,
      add_sub_cancel_right] using first
  have square : HasSum (fun n : ℕ => p n*(n:ℝ)^2) 2 := by
    convert factorial.add first using 1
    · funext n; ring
    · norm_num
  have lp : MemLp (fun n : ℕ => (n:ℝ)) 2 (poissonMeasure 1) := by
    apply (memLp_two_iff_integrable_sq (.of_discrete : Measurable (fun n : ℕ => (n:ℝ))).aestronglyMeasurable).mpr
    apply integrable_poissonMeasure_iff.mpr
    simpa [p, Real.norm_of_nonneg (sq_nonneg _)] using square.summable
  have mean : (∫ j : ℕ, (j:ℝ) ∂poissonMeasure 1) = 1 := by
    rw [integral_poissonMeasure]
    simpa [p] using first.tsum_eq
  have two : (∫ j : ℕ, (j:ℝ)^2 ∂poissonMeasure 1) = 2 := by
    rw [integral_poissonMeasure]
    simpa [p] using square.tsum_eq
  refine ⟨lp,mean,?_⟩
  rw [variance_eq_sub lp]
  change (∫ j : ℕ, (j:ℝ)^2 ∂poissonMeasure 1) - (∫ j : ℕ, (j:ℝ) ∂poissonMeasure 1)^2 = 1
  rw [two,mean]; norm_num

/-- Centered Poisson(1) multipliers `ξ - 1` have mean zero and second moment one. -/
theorem poisson_centered :
    MemLp (fun j : ℕ ↦ (j : ℝ) - 1) 2 (poissonMeasure 1) ∧
      ∫ j : ℕ, ((j : ℝ) - 1) ∂poissonMeasure 1 = 0 ∧
      ∫ j : ℕ, ((j : ℝ) - 1) ^ 2 ∂poissonMeasure 1 = 1 := by
  obtain ⟨lp, one, var⟩ := poisson_moments
  refine ⟨lp.sub (memLp_const 1), ?_, ?_⟩
  · rw [integral_sub (lp.integrable one_le_two) (integrable_const 1), one]
    simp
  · rw [variance_eq_integral lp.aemeasurable, one] at var
    exact var

end InferenceToolkit
