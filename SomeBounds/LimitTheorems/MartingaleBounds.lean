/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Deterministic inequalities for the McLeish argument

* `norm_cexp_div_sub_le`: `|e^{ia}/(1+ia) - e^{-a²/2}| ≤ 2|a|³` for `|a| ≤ 1`.
* `norm_prod_sub_prod_le`: for factors of norm at most one,
  `|∏ uᵢ - ∏ vᵢ| ≤ ∑ |uᵢ - vᵢ|`.
* `stopped_prod_le`: the stopping invariant
  `∏_{i<j} (1 + t² zᵢ²) ≤ e^{2t²}(1 + t² D)` for the increments stopped once
  their running square sum exceeds `2`, when every square is at most `D`.
-/

@[expose] public noncomputable section

open Complex Finset

namespace InferenceToolkit

theorem norm_one_add_I_mul (a : ℝ) : ‖(1 : ℂ) + I * a‖ = Real.sqrt (1 + a ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  congr 1
  simp; ring

theorem one_le_norm_one_add_I_mul (a : ℝ) : 1 ≤ ‖(1 : ℂ) + I * a‖ := by
  rw [norm_one_add_I_mul]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg a])

theorem one_add_I_mul_ne_zero (a : ℝ) : (1 : ℂ) + I * a ≠ 0 := by
  intro h
  have := one_le_norm_one_add_I_mul a
  rw [h, norm_zero] at this
  linarith

/-- `|e^{ia} - (1+ia)e^{-a²/2}| ≤ 2|a|³` for `|a| ≤ 1`. -/
theorem norm_cexp_sub_mul_le {a : ℝ} (ha : |a| ≤ 1) :
    ‖exp (I * a) - (1 + I * a) * exp (-(a ^ 2 / 2 : ℝ))‖ ≤ 2 * |a| ^ 3 := by
  have hIa : ‖(I * a : ℂ)‖ = |a| := by simp
  have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have h1 := Complex.exp_bound (x := I * a) (by rw [hIa]; exact ha) (n := 3) (by norm_num)
  rw [hIa] at h1
  have hA : ‖exp (I * a) - (1 + I * a - ((a ^ 2 / 2 : ℝ) : ℂ))‖ ≤ |a| ^ 3 * (2 / 9) := by
    have hs3 : ∑ m ∈ range 3, (I * a : ℂ) ^ m / m.factorial =
        1 + I * a - ((a ^ 2 / 2 : ℝ) : ℂ) := by
      simp [Finset.sum_range_succ, mul_pow, Complex.ofReal_pow]
      ring_nf
    rw [hs3] at h1
    refine h1.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  set c : ℝ := a ^ 2 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by linarith
  have hnc : ‖((-c : ℝ) : ℂ)‖ = c := by simp [abs_of_nonneg hc0]
  have h2 := Complex.exp_bound (x := ((-c : ℝ) : ℂ)) (by rw [hnc]; exact hc1) (n := 2) (by norm_num)
  rw [hnc] at h2
  have hB : ‖exp ((-c : ℝ) : ℂ) - (1 - (c : ℂ))‖ ≤ c ^ 2 * (3 / 4) := by
    have hs2 : ∑ m ∈ range 2, (((-c : ℝ) : ℂ)) ^ m / m.factorial = 1 - (c : ℂ) := by
      simp [Finset.sum_range_succ]; ring
    rw [hs2] at h2
    refine h2.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  set A := exp (I * a) with hAdef
  set B := exp ((-c : ℝ) : ℂ) with hBdef
  have hid : A - (1 + I * a) * B =
      (A - (1 + I * a - (c : ℂ))) - (1 + I * a) * (B - (1 - (c : ℂ))) + I * a * (c : ℂ) := by
    ring
  rw [show (-(c : ℂ)) = ((-c : ℝ) : ℂ) by push_cast; ring, ← hBdef, hid]
  have hnorm1 : ‖(1 : ℂ) + I * a‖ ≤ 2 := by
    rw [norm_one_add_I_mul, Real.sqrt_le_left (by norm_num)]
    linarith
  have hc2 : c ^ 2 ≤ |a| ^ 3 / 4 := by
    have h4 : a ^ 4 ≤ |a| ^ 3 := by
      have e : a ^ 4 = |a| ^ 3 * |a| := by
        rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ← sq_abs a]; ring
      rw [e]; exact mul_le_of_le_one_right (by positivity) ha
    have e2 : c ^ 2 = a ^ 4 / 4 := by rw [hc]; ring
    rw [e2]; linarith
  have hac : ‖I * (a : ℂ) * (c : ℂ)‖ = |a| ^ 3 / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0, hc, ← sq_abs a]
    ring
  calc ‖(A - (1 + I * a - (c : ℂ))) - (1 + I * a) * (B - (1 - (c : ℂ))) + I * a * (c : ℂ)‖
      ≤ ‖A - (1 + I * a - (c : ℂ))‖ + ‖(1 + I * a) * (B - (1 - (c : ℂ)))‖ +
          ‖I * (a : ℂ) * (c : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ |a| ^ 3 * (2 / 9) + 2 * (c ^ 2 * (3 / 4)) + |a| ^ 3 / 2 := by
        rw [norm_mul, hac]
        exact add_le_add (add_le_add hA
          (mul_le_mul hnorm1 hB (norm_nonneg _) (by norm_num))) le_rfl
    _ ≤ 2 * |a| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg a) 3]

/-- `|e^{ia}/(1+ia) - e^{-a²/2}| ≤ 2|a|³` for `|a| ≤ 1`. -/
theorem norm_cexp_div_sub_le {a : ℝ} (ha : |a| ≤ 1) :
    ‖exp (I * a) / (1 + I * a) - exp (-(a ^ 2 / 2 : ℝ))‖ ≤ 2 * |a| ^ 3 := by
  have hne := one_add_I_mul_ne_zero a
  have hid : exp (I * a) / (1 + I * a) - exp (-(a ^ 2 / 2 : ℝ)) =
      (exp (I * a) - (1 + I * a) * exp (-(a ^ 2 / 2 : ℝ))) / (1 + I * a) := by
    field_simp
  rw [hid, norm_div]
  exact (div_le_self (norm_nonneg _) (one_le_norm_one_add_I_mul a)).trans
    (norm_cexp_sub_mul_le ha)

/-- For factors of norm at most one, `|∏ uᵢ - ∏ vᵢ| ≤ ∑ |uᵢ - vᵢ|`. -/
theorem norm_prod_sub_prod_le (k : ℕ) (u v : ℕ → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ range k, u i - ∏ i ∈ range k, v i‖ ≤ ∑ i ∈ range k, ‖u i - v i‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hpu : ‖∏ i ∈ range k, u i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hu i
    have hid : (∏ i ∈ range k, u i) * u k - (∏ i ∈ range k, v i) * v k =
        (∏ i ∈ range k, u i) * (u k - v k) + (∏ i ∈ range k, u i - ∏ i ∈ range k, v i) * v k := by
      ring
    rw [hid]
    calc _ ≤ ‖(∏ i ∈ range k, u i) * (u k - v k)‖ +
          ‖(∏ i ∈ range k, u i - ∏ i ∈ range k, v i) * v k‖ := norm_add_le _ _
      _ ≤ 1 * ‖u k - v k‖ + (∑ i ∈ range k, ‖u i - v i‖) * 1 := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hpu (norm_nonneg _))
            (mul_le_mul ih (hv k) (norm_nonneg _) (sum_nonneg fun i _ ↦ norm_nonneg _))
      _ = _ := by ring

/-- The running square sum `∑_{l<i} xₗ²`. -/
def prefixSq (x : ℕ → ℝ) (i : ℕ) : ℝ := ∑ l ∈ range i, (x l) ^ 2

/-- Increments stopped once the running square sum exceeds `2`. -/
def stopSq (x : ℕ → ℝ) (i : ℕ) : ℝ := if prefixSq x i ≤ 2 then x i else 0

theorem prefixSq_nonneg (x : ℕ → ℝ) (i : ℕ) : 0 ≤ prefixSq x i :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Stopping invariant.** -/
theorem stopped_prod_le (x : ℕ → ℝ) (t D : ℝ) (j : ℕ) (hD0 : 0 ≤ D)
    (hD : ∀ i < j, (x i) ^ 2 ≤ D) :
    ∏ i ∈ range j, (1 + t ^ 2 * (stopSq x i) ^ 2) ≤
      Real.exp (2 * t ^ 2) * (1 + t ^ 2 * D) := by
  -- invariant
  have key : ∀ m ≤ j,
      (prefixSq x m ≤ 2 ∧
        ∏ i ∈ range m, (1 + t ^ 2 * (stopSq x i) ^ 2) ≤ Real.exp (t ^ 2 * prefixSq x m)) ∨
      (2 < prefixSq x m ∧
        ∏ i ∈ range m, (1 + t ^ 2 * (stopSq x i) ^ 2) ≤ Real.exp (2 * t ^ 2) * (1 + t ^ 2 * D)) := by
    intro m hm
    induction m with
    | zero => left; simp [prefixSq]
    | succ m ih =>
      have hm' : m < j := Nat.lt_of_succ_le hm
      have hpre : prefixSq x (m + 1) = prefixSq x m + (x m) ^ 2 := by
        simp [prefixSq, sum_range_succ]
      rw [prod_range_succ, hpre]
      rcases ih hm'.le with ⟨hle, hP⟩ | ⟨hgt, hP⟩
      · have hz : stopSq x m = x m := by simp [stopSq, hle]
        rw [hz]
        have hfac : 0 ≤ 1 + t ^ 2 * (x m) ^ 2 := by positivity
        by_cases h2 : prefixSq x m + (x m) ^ 2 ≤ 2
        · left
          refine ⟨h2, ?_⟩
          calc _ ≤ Real.exp (t ^ 2 * prefixSq x m) * (1 + t ^ 2 * (x m) ^ 2) :=
                mul_le_mul_of_nonneg_right hP hfac
            _ ≤ Real.exp (t ^ 2 * prefixSq x m) * Real.exp (t ^ 2 * (x m) ^ 2) := by
                gcongr
                linarith [Real.add_one_le_exp (t ^ 2 * (x m) ^ 2)]
            _ = Real.exp (t ^ 2 * (prefixSq x m + (x m) ^ 2)) := by
                rw [← Real.exp_add]; ring_nf
        · right
          refine ⟨lt_of_not_ge h2, ?_⟩
          calc _ ≤ Real.exp (t ^ 2 * prefixSq x m) * (1 + t ^ 2 * (x m) ^ 2) :=
                mul_le_mul_of_nonneg_right hP hfac
            _ ≤ Real.exp (2 * t ^ 2) * (1 + t ^ 2 * D) := by
                refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (by positivity) (by positivity)
                · have := mul_le_mul_of_nonneg_left hle (sq_nonneg t); linarith
                · have := mul_le_mul_of_nonneg_left (hD m hm') (sq_nonneg t); linarith
      · right
        have hz : stopSq x m = 0 := by simp [stopSq, not_le.mpr hgt]
        rw [hz]
        refine ⟨by linarith [sq_nonneg (x m)], ?_⟩
        simpa using hP
  rcases key j le_rfl with ⟨hle, hP⟩ | ⟨_, hP⟩
  · refine hP.trans ?_
    calc Real.exp (t ^ 2 * prefixSq x j) ≤ Real.exp (2 * t ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left hle (sq_nonneg t); linarith
      _ ≤ Real.exp (2 * t ^ 2) * (1 + t ^ 2 * D) :=
          le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith [sq_nonneg t])
  · exact hP

end InferenceToolkit
