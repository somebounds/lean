/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.MartingaleMcLeishRow

/-! # One row: the characteristic-function estimate

For the stopped sequence `zᵢ` of a martingale difference row `xᵢ` with
`U = ∑_{i<k} xᵢ²`, `S = ∑_{i<k} zᵢ`, `c = e^{-t²/2}` and the bad event
`Bad = {∃ i<k, η ≤ |xᵢ|} ∪ {θ ≤ |U - 1|}`,

  `‖E e^{itS} - c‖ ≤ δ(1 + E G) + ε' E G + (1 + 1/(4ε')) P(Bad)`,

with `G = e^{2t²}(1 + t² D)` from `MartingaleMcLeishRow`, whenever the
parameters satisfy `|t| η ≤ 1`, `θ ≤ 1`, `4|t|³η ≤ δ/2` and `t²θ/2 ≤ δ/2`.
The proof writes `e^{itS} = T W` with the McLeish product `T` and
`W = ∏ e^{itzᵢ}/(1 + itzᵢ)` and uses `E T = 1`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped Topology

namespace InferenceToolkit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this hv hu (le_of_not_ge huv)
  have h1 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
  have h4 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 : 0 ≤ 1 - Real.exp (-(v - u)) := by
    have : Real.exp (-(v - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  calc Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
        rw [h2]; ring
    _ ≤ 1 * (v - u) := mul_le_mul h4 h3 h5 zero_le_one
    _ = -(u - v) := by ring

/-- The quotient factors `e^{ia}/(1+ia)`. -/
def quotFac (a : ℝ) : ℂ := exp (I * a) / (1 + I * a)

theorem norm_quotFac_le (a : ℝ) : ‖quotFac a‖ ≤ 1 := by
  unfold quotFac
  have h : ‖exp (I * (a : ℂ))‖ = 1 := by
    rw [show (I * (a : ℂ)) = ((a : ℂ) * I) by ring]; exact Complex.norm_exp_ofReal_mul_I a
  rw [norm_div, h]
  exact div_le_one_of_le₀ (one_le_norm_one_add_I_mul a) (norm_nonneg _)

theorem norm_cexp_neg_real_le {b : ℝ} (hb : 0 ≤ b) : ‖exp ((-b : ℝ) : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- `(1 + ia) · e^{ia}/(1+ia) = e^{ia}`. -/
theorem one_add_mul_quotFac (a : ℝ) : (1 + I * a) * quotFac a = exp (I * a) := by
  unfold quotFac
  field_simp [one_add_I_mul_ne_zero a]

/-- **Deterministic bound off the bad event.** If `|t xᵢ| ≤ 1` and
`|xᵢ| < η` for all `i < k`, then
`‖∏ quotFac (t xᵢ) - e^{-t² ∑ xᵢ²/2}‖ ≤ 2|t|³ η ∑ xᵢ²`. -/
theorem norm_prod_quotFac_sub_le (t η : ℝ) (k : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i < k, |x i| < η) (ht : |t| * η ≤ 1) :
    ‖∏ i ∈ range k, quotFac (t * x i) -
        exp ((-(t ^ 2 * (∑ i ∈ range k, (x i) ^ 2) / 2) : ℝ) : ℂ)‖ ≤
      2 * |t| ^ 3 * η * ∑ i ∈ range k, (x i) ^ 2 := by
  have hexp : exp ((-(t ^ 2 * (∑ i ∈ range k, (x i) ^ 2) / 2) : ℝ) : ℂ) =
      ∏ i ∈ range k, exp ((-((t * x i) ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp]
  refine (norm_prod_sub_prod_le k _ _ (fun i ↦ norm_quotFac_le _)
    (fun i ↦ norm_cexp_neg_real_le (by positivity))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hxi := hx i (mem_range.mp hi)
  have hta : |t * x i| ≤ 1 := by
    rw [abs_mul]
    calc |t| * |x i| ≤ |t| * η := mul_le_mul_of_nonneg_left hxi.le (abs_nonneg t)
      _ ≤ 1 := ht
  have hb : ‖quotFac (t * x i) - exp ((-((t * x i) ^ 2 / 2) : ℝ) : ℂ)‖ ≤ 2 * |t * x i| ^ 3 := by
    have h := norm_cexp_div_sub_le hta
    unfold quotFac
    push_cast at h ⊢
    exact h
  refine hb.trans ?_
  rw [abs_mul, mul_pow]
  have h3 : |x i| ^ 3 ≤ η * (x i) ^ 2 := by
    rw [← sq_abs (x i), pow_succ]
    have := mul_le_mul_of_nonneg_left hxi.le (sq_nonneg |x i|)
    linarith
  calc 2 * (|t| ^ 3 * |x i| ^ 3) ≤ 2 * (|t| ^ 3 * (η * (x i) ^ 2)) := by
        gcongr
    _ = 2 * |t| ^ 3 * η * (x i) ^ 2 := by ring

section Row

variable (F : ℕ → MeasurableSpace Ω) (hF : Monotone F) (hFle : ∀ j, F j ≤ mΩ)
  (x : ℕ → Ω → ℝ) (hxm : ∀ i, StronglyMeasurable[F (i + 1)] (x i))

/-- The bad event. -/
def badEvent (k : ℕ) (η θ : ℝ) : Set Ω :=
  {ω | ∃ i < k, η ≤ |x i ω|} ∪ {ω | θ ≤ |∑ i ∈ range k, (x i ω) ^ 2 - 1|}

/-- `G = e^{2t²}(1 + t² D)`. -/
def mcleishBound (t : ℝ) (k : ℕ) (ω : Ω) : ℝ := Real.exp (2 * t ^ 2) * (1 + t ^ 2 * sqBound x k ω)

theorem stopRow_eq_of_sum_le {k : ℕ} {ω : Ω} (hU : ∑ i ∈ range k, (x i ω) ^ 2 ≤ 2) {i : ℕ}
    (hi : i < k) : stopRow x i ω = x i ω := by
  unfold stopRow stopSq
  have : prefixSq (fun l ↦ x l ω) i ≤ 2 := by
    refine le_trans ?_ hU
    unfold prefixSq
    exact Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hi.le)
      (fun _ _ _ ↦ sq_nonneg _)
  simp [this]

/-- **Pointwise bound.** -/
theorem pointwise_bound (t δ ε' η θ : ℝ) (k : ℕ) (hδ : 0 ≤ δ) (hε' : 0 < ε') (hη : 0 < η)
    (htη : |t| * η ≤ 1) (hθ : θ ≤ 1) (h1 : 4 * |t| ^ 3 * η ≤ δ / 2)
    (h2 : t ^ 2 * θ / 2 ≤ δ / 2) (ω : Ω) :
    ‖exp (I * t * (∑ i ∈ range k, stopRow x i ω : ℝ)) -
        exp ((-(t ^ 2 / 2) : ℝ) : ℂ) * mcleish t (stopRow x) k ω‖ ≤
      δ * (1 + mcleishBound x t k ω) + ε' * mcleishBound x t k ω +
        (1 + 1 / (4 * ε')) * (badEvent x k η θ).indicator 1 ω := by
  set T := mcleish t (stopRow x) k ω with hTdef
  set c : ℂ := exp ((-(t ^ 2 / 2) : ℝ) : ℂ) with hcdef
  set G := mcleishBound x t k ω with hGdef
  have hTG : ‖T‖ ^ 2 ≤ G := norm_sq_mcleish_stopRow_le x t le_rfl ω
  have hG0 : 0 ≤ G := (sq_nonneg _).trans hTG
  have hc1 : ‖c‖ ≤ 1 := norm_cexp_neg_real_le (by positivity)
  -- `e^{itS} = T W`
  set W := ∏ i ∈ range k, quotFac (t * stopRow x i ω) with hWdef
  have hTW : T * W = exp (I * t * (∑ i ∈ range k, stopRow x i ω : ℝ)) := by
    rw [hTdef, hWdef, mcleish, ← Finset.prod_mul_distrib]
    have : ∀ i ∈ range k, (1 + I * t * (stopRow x i ω : ℂ)) * quotFac (t * stopRow x i ω) =
        exp (I * ((t * stopRow x i ω : ℝ) : ℂ)) := fun i _ ↦ by
      rw [← one_add_mul_quotFac]; push_cast; ring
    rw [Finset.prod_congr rfl this, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnormTW : ‖T * W‖ = 1 := by
    rw [hTW, show I * (t : ℂ) * ((∑ i ∈ range k, stopRow x i ω : ℝ) : ℂ) =
      (((t * ∑ i ∈ range k, stopRow x i ω) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [← hTW]
  have hId : T * W - c * T = T * (W - c) := by ring
  rw [hId]
  have hind0 : 0 ≤ (badEvent x k η θ).indicator (1 : Ω → ℝ) ω :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hamgm : ‖T‖ ≤ ε' * ‖T‖ ^ 2 + 1 / (4 * ε') := by
    have key : ε' * ‖T‖ ^ 2 + 1 / (4 * ε') - ‖T‖ = (2 * ε' * ‖T‖ - 1) ^ 2 / (4 * ε') := by
      field_simp; ring
    have : 0 ≤ (2 * ε' * ‖T‖ - 1) ^ 2 / (4 * ε') := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  by_cases hbad : ω ∈ badEvent x k η θ
  · rw [Set.indicator_of_mem hbad, Pi.one_apply, mul_one]
    calc ‖T * (W - c)‖ = ‖T * W - c * T‖ := by rw [hId]
      _ ≤ ‖T * W‖ + ‖c * T‖ := norm_sub_le _ _
      _ ≤ 1 + ‖T‖ := by rw [hnormTW, norm_mul]; nlinarith [norm_nonneg T]
      _ ≤ 1 + (ε' * G + 1 / (4 * ε')) := by
          have := mul_le_mul_of_nonneg_left hTG hε'.le
          linarith
      _ ≤ _ := by nlinarith [mul_nonneg hδ (show 0 ≤ 1 + G by linarith)]
  · rw [Set.indicator_of_notMem hbad, mul_zero, add_zero]
    simp only [badEvent, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and,
      not_le] at hbad
    obtain ⟨hmax, hU⟩ := hbad
    have hU1 := abs_lt.mp hU
    have hU2 : ∑ i ∈ range k, (x i ω) ^ 2 ≤ 2 := by linarith
    have hz : ∀ i < k, stopRow x i ω = x i ω := fun i hi ↦ stopRow_eq_of_sum_le x hU2 hi
    have hW : W = ∏ i ∈ range k, quotFac (t * x i ω) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hz i (mem_range.mp hi)]
    have hWc : ‖W - c‖ ≤ δ := by
      rw [hW]
      set U := ∑ i ∈ range k, (x i ω) ^ 2 with hUdef
      have ha := norm_prod_quotFac_sub_le t η k (fun i ↦ x i ω) hmax htη
      have hb : ‖exp ((-(t ^ 2 * U / 2) : ℝ) : ℂ) - c‖ ≤ t ^ 2 * θ / 2 := by
        rw [hcdef, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        have hU0' : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        refine (abs_exp_neg_sub_exp_neg_le
          (div_nonneg (mul_nonneg (sq_nonneg t) hU0') zero_le_two) (by positivity)).trans ?_
        rw [show t ^ 2 * U / 2 - t ^ 2 / 2 = t ^ 2 / 2 * (U - 1) by ring, abs_mul,
          abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left hU.le (show 0 ≤ t ^ 2 / 2 by positivity)
        linarith
      have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc ‖∏ i ∈ range k, quotFac (t * x i ω) - c‖
          ≤ ‖∏ i ∈ range k, quotFac (t * x i ω) - exp ((-(t ^ 2 * U / 2) : ℝ) : ℂ)‖ +
              ‖exp ((-(t ^ 2 * U / 2) : ℝ) : ℂ) - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * |t| ^ 3 * η * U + t ^ 2 * θ / 2 := add_le_add ha hb
        _ ≤ δ := by
            have : 2 * |t| ^ 3 * η * U ≤ 2 * |t| ^ 3 * η * 2 :=
              mul_le_mul_of_nonneg_left hU2 (by positivity)
            linarith
    calc ‖T * (W - c)‖ = ‖T‖ * ‖W - c‖ := norm_mul _ _
      _ ≤ ‖T‖ * δ := mul_le_mul_of_nonneg_left hWc (norm_nonneg _)
      _ ≤ (1 + G) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ
          nlinarith [norm_nonneg T]
      _ ≤ _ := by nlinarith [mul_nonneg hε'.le hG0]

end Row

end InferenceToolkit
