/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.LimitTheorems.MartingaleCharFun
public import SomeBounds.Inference.InferenceSlutsky
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # McLeish's central limit theorem for martingale difference arrays

Rows live on varying probability spaces `(Ωr n, P n)` with filtrations
`F n : ℕ → MeasurableSpace (Ωr n)`. If the increments `x n i` (`i < k n`) form a
square-integrable martingale difference array with
* `∑_{i<k} xᵢ² → 1` in probability,
* `max_{i<k} |xᵢ| → 0` in probability, and
* `E[1 + ∑_{i<k} xᵢ² 1{|xᵢ| > 1}]` bounded,

then `∑_{i<k} xᵢ →d N(0,1)` (McLeish 1974, Theorem 2.3; Hall and Heyde 1980,
Theorem 3.2 under its condition (3.3)).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped Topology

namespace InferenceToolkit

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (F : ℕ → MeasurableSpace Ω) (hF : Monotone F) (hFle : ∀ j, F j ≤ mΩ)
  (x : ℕ → Ω → ℝ) (hxm : ∀ i, StronglyMeasurable[F (i + 1)] (x i))

include hFle hxm in
theorem measurableSet_badEvent (k : ℕ) (η θ : ℝ) : MeasurableSet (badEvent x k η θ) := by
  have hm : ∀ i, Measurable (x i) := fun i ↦ ((hxm i).mono (hFle _)).measurable
  refine MeasurableSet.union ?_ ?_
  · have : {ω | ∃ i < k, η ≤ |x i ω|} = ⋃ i ∈ range k, {ω | η ≤ |x i ω|} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun i _ ↦
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hm i))
  · exact measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((Finset.measurable_fun_sum _ fun i _ ↦ (hm i).pow_const 2).sub_const 1))

include hF hFle hxm in
/-- **Integrated row estimate.** -/
theorem norm_integral_exp_sub_le (hx2 : ∀ i, MemLp (x i) 2 P)
    (hmds : ∀ i, P[x i | F i] =ᵐ[P] 0) (t δ ε' η θ : ℝ) (k : ℕ) (hδ : 0 ≤ δ) (hε' : 0 < ε')
    (hη : 0 < η) (htη : |t| * η ≤ 1) (hθ : θ ≤ 1) (h1 : 4 * |t| ^ 3 * η ≤ δ / 2)
    (h2 : t ^ 2 * θ / 2 ≤ δ / 2) :
    ‖∫ ω, exp (I * t * (∑ i ∈ range k, stopRow x i ω : ℝ)) ∂P - exp ((-(t ^ 2 / 2) : ℝ) : ℂ)‖ ≤
      δ * (1 + ∫ ω, mcleishBound x t k ω ∂P) + ε' * ∫ ω, mcleishBound x t k ω ∂P +
        (1 + 1 / (4 * ε')) * P.real (badEvent x k η θ) := by
  set c : ℂ := exp ((-(t ^ 2 / 2) : ℝ) : ℂ)
  have hzm : ∀ i, Measurable (stopRow x i) := fun i ↦
    ((stronglyMeasurable_stopRow F hF x hxm i).mono (hFle _)).measurable
  have hSm : Measurable fun ω ↦ (∑ i ∈ range k, stopRow x i ω : ℝ) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hzm i
  have hE : Integrable (fun ω ↦ exp (I * t * (∑ i ∈ range k, stopRow x i ω : ℝ))) P := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ le_of_eq ?_)
    rw [show I * (t : ℂ) * ((∑ i ∈ range k, stopRow x i ω : ℝ) : ℂ) =
      (((t * ∑ i ∈ range k, stopRow x i ω) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hT : Integrable (mcleish t (stopRow x) k) P :=
    (memLp_mcleish_stopped F hF hFle x hxm hx2 t (le_refl k)).integrable one_le_two
  have hET := integral_mcleish_stopped F hF hFle x hxm hx2 hmds t k
  have hGi : Integrable (mcleishBound x t k) P :=
    ((integrable_const 1).add ((integrable_sqBound F hFle x hxm hx2 k).const_mul _)).const_mul _
  have hbad := measurableSet_badEvent F hFle x hxm k η θ
  have hId : ∫ ω, exp (I * t * (∑ i ∈ range k, stopRow x i ω : ℝ)) ∂P - c =
      ∫ ω, (exp (I * t * (∑ i ∈ range k, stopRow x i ω : ℝ)) - c * mcleish t (stopRow x) k ω) ∂P := by
    rw [integral_sub hE (hT.const_mul c), integral_const_mul, hET, mul_one]
  rw [hId]
  have hbd : Integrable (fun ω ↦ δ * (1 + mcleishBound x t k ω) + ε' * mcleishBound x t k ω +
      (1 + 1 / (4 * ε')) * (badEvent x k η θ).indicator 1 ω) P :=
    ((((integrable_const 1).add hGi).const_mul δ).add (hGi.const_mul ε')).add
      (((integrable_const (1 : ℝ)).indicator hbad).const_mul _)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ norm_nonneg _) hbd
    (ae_of_all _ fun ω ↦ pointwise_bound x t δ ε' η θ k hδ hε' hη htη hθ h1 h2 ω)).trans
    (le_of_eq ?_)
  have i1 : Integrable (fun ω ↦ δ * (1 + mcleishBound x t k ω)) P :=
    ((integrable_const 1).add hGi).const_mul δ
  have i2 : Integrable (fun ω ↦ ε' * mcleishBound x t k ω) P := hGi.const_mul ε'
  have i3 : Integrable (fun ω ↦ (1 + 1 / (4 * ε')) * (badEvent x k η θ).indicator 1 ω) P :=
    ((integrable_const (1 : ℝ)).indicator hbad).const_mul _
  have i4 : Integrable (fun ω ↦ (1 : ℝ) + mcleishBound x t k ω) P := (integrable_const 1).add hGi
  have i12 : Integrable (fun ω ↦ δ * (1 + mcleishBound x t k ω) + ε' * mcleishBound x t k ω) P :=
    i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add (integrable_const 1) hGi, integral_indicator_one hbad]
  simp

end Row

section Array

variable {Ωr : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ωr n)]
  {P : (n : ℕ) → Measure (Ωr n)} [∀ n, IsProbabilityMeasure (P n)]

theorem integral_mcleishBound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (x : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) (hD : Integrable (sqBound x k) P) :
    ∫ ω, mcleishBound x t k ω ∂P = Real.exp (2 * t ^ 2) * (1 + t ^ 2 * ∫ ω, sqBound x k ω ∂P) := by
  unfold mcleishBound
  rw [integral_const_mul, integral_add (integrable_const 1) (hD.const_mul _), integral_const_mul]
  simp

/-- `charFun` of a real random variable as an integral of `e^{itX}`. -/
theorem charFun_map_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (t : ℝ) :
    charFun (P.map X) t = ∫ ω, exp (I * t * (X ω : ℂ)) ∂P := by
  rw [charFun_apply_real, integral_map hX (by fun_prop)]
  congr 1
  ext ω
  congr 1
  ring

/-- **McLeish's CLT for martingale difference arrays.** -/
theorem mcleish_clt (F : (n : ℕ) → ℕ → MeasurableSpace (Ωr n)) (hF : ∀ n, Monotone (F n))
    (hFle : ∀ n j, F n j ≤ mΩ n) (k : ℕ → ℕ) (x : (n : ℕ) → ℕ → Ωr n → ℝ)
    (hxm : ∀ n i, StronglyMeasurable[F n (i + 1)] (x n i))
    (hx2 : ∀ n i, MemLp (x n i) 2 (P n)) (hmds : ∀ n i, (P n)[x n i | F n i] =ᵐ[P n] 0)
    (hU : VanishesInProbability P atTop (fun n ω ↦ ∑ i ∈ range (k n), (x n i ω) ^ 2 - 1))
    (hmax : ∀ η > (0 : ℝ),
      Tendsto (fun n ↦ (P n).real {ω | ∃ i < k n, η ≤ |x n i ω|}) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ n, ∫ ω, sqBound (x n) (k n) ω ∂P n ≤ B) :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ range (k n), x n i ω) atTop id P
      (gaussianReal 0 1) := by
  have hxmeas : ∀ n i, Measurable (x n i) := fun n i ↦ ((hxm n i).mono (hFle n _)).measurable
  have hzm : ∀ n i, Measurable (stopRow (x n) i) := fun n i ↦
    ((stronglyMeasurable_stopRow (F n) (hF n) (x n) (hxm n) i).mono (hFle n _)).measurable
  set Sz : (n : ℕ) → Ωr n → ℝ := fun n ω ↦ ∑ i ∈ range (k n), stopRow (x n) i ω with hSz
  have hSzm : ∀ n, Measurable (Sz n) := fun n ↦
    Finset.measurable_fun_sum _ fun i _ ↦ hzm n i
  -- Step 1: the stopped sums converge in distribution
  have hstop : TendstoInDistribution Sz atTop id P (gaussianReal 0 1) := by
    refine (tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (hSzm n).aemeasurable)
      aemeasurable_id).mpr fun t ↦ ?_
    have hlim : charFun ((gaussianReal 0 1).map id) t = exp ((-(t ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Measure.map_id, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rw [hlim]
    rw [Metric.tendsto_nhds]
    intro γ hγ
    set B' := max B 0 with hB'
    set Gm := Real.exp (2 * t ^ 2) * (1 + t ^ 2 * B') with hGm
    have hGm0 : 0 ≤ Gm := by positivity
    set δ := γ / (4 * (Gm + 1)) with hδdef
    have hδ0 : 0 < δ := by positivity
    set η := min (1 / (|t| + 1)) (δ / (8 * (|t| ^ 3 + 1))) with hηdef
    set θ := min 1 (δ / (t ^ 2 + 1)) with hθdef
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hθ0 : 0 < θ := lt_min one_pos (by positivity)
    have htη : |t| * η ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (min_le_left (1 / (|t| + 1)) (δ / (8 * (|t| ^ 3 + 1))))
        (abs_nonneg t)
      refine h.trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have hθ1 : θ ≤ 1 := min_le_left _ _
    have h1 : 4 * |t| ^ 3 * η ≤ δ / 2 := by
      have h := mul_le_mul_of_nonneg_left (min_le_right (1 / (|t| + 1)) (δ / (8 * (|t| ^ 3 + 1))))
        (show 0 ≤ 4 * |t| ^ 3 by positivity)
      refine h.trans ?_
      rw [show 4 * |t| ^ 3 * (δ / (8 * (|t| ^ 3 + 1))) = δ / 2 * (|t| ^ 3 / (|t| ^ 3 + 1)) by
        field_simp; ring]
      have : |t| ^ 3 / (|t| ^ 3 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    have h2 : t ^ 2 * θ / 2 ≤ δ / 2 := by
      have h := mul_le_mul_of_nonneg_left (min_le_right 1 (δ / (t ^ 2 + 1))) (sq_nonneg t)
      have : t ^ 2 * (δ / (t ^ 2 + 1)) ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    -- the bad-event probability is eventually small
    set K := 1 + 1 / (4 * δ) with hK
    have hK0 : 0 < K := by positivity
    have hbad : Tendsto (fun n ↦ (P n).real (badEvent (x n) (k n) η θ)) atTop (𝓝 0) := by
      have h := (hmax η hη0).add (hU θ hθ0)
      rw [add_zero] at h
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h
      refine (measureReal_union_le _ _).trans (le_of_eq ?_)
      simp [Real.norm_eq_abs]
    filter_upwards [(Metric.tendsto_nhds.mp hbad) (γ / (4 * K)) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
    rw [dist_eq_norm, charFun_map_eq (hSzm n).aemeasurable]
    have hD := integrable_sqBound (F n) (hFle n) (x n) (hxm n) (hx2 n) (k n)
    have hGle : ∫ ω, mcleishBound (x n) t (k n) ω ∂P n ≤ Gm := by
      rw [integral_mcleishBound _ _ _ hD, hGm]
      gcongr
      exact (hB n).trans (le_max_left _ _)
    have hG0 : 0 ≤ ∫ ω, mcleishBound (x n) t (k n) ω ∂P n :=
      integral_nonneg fun ω ↦ by unfold mcleishBound; have := sqBound_nonneg (x n) (k n) ω; positivity
    have hest := norm_integral_exp_sub_le (F n) (hF n) (hFle n) (x n) (hxm n) (hx2 n) (hmds n)
      t δ δ η θ (k n) hδ0.le (by positivity) hη0 htη hθ1 h1 h2
    refine hest.trans_lt ?_
    have e1 : δ * (1 + ∫ ω, mcleishBound (x n) t (k n) ω ∂P n) ≤ γ / 4 := by
      have hne : Gm + 1 ≠ 0 := by positivity
      calc _ ≤ δ * (1 + Gm) := by gcongr
        _ = γ / 4 := by rw [hδdef]; field_simp; ring
    have e2 : δ * ∫ ω, mcleishBound (x n) t (k n) ω ∂P n ≤ γ / 4 := by
      have hne : Gm + 1 ≠ 0 := by positivity
      calc _ ≤ δ * (Gm + 1) := by gcongr; linarith
        _ = γ / 4 := by rw [hδdef]; field_simp
    have e3 : K * (P n).real (badEvent (x n) (k n) η θ) < γ / 4 := by
      calc K * (P n).real (badEvent (x n) (k n) η θ) < K * (γ / (4 * K)) :=
            mul_lt_mul_of_pos_left hn hK0
        _ = γ / 4 := by field_simp
    linarith
  -- Step 2: the stopped and original sums agree off `{|U - 1| ≥ 1}`
  refine tendstoInDistribution_of_vanishing_sub _ hstop ?_
    (fun n ↦ (Finset.measurable_fun_sum _ fun i _ ↦ hxmeas n i).aemeasurable)
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hU 1 one_pos)
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  rw [Real.norm_eq_abs] at hlt
  have hU2 : ∑ i ∈ range (k n), (x n i ω) ^ 2 ≤ 2 := by linarith [(abs_lt.mp hlt).2]
  have heq : ∑ i ∈ range (k n), x n i ω - Sz n ω = 0 := by
    rw [hSz, sub_eq_zero]
    exact Finset.sum_congr rfl fun i hi ↦
      (stopRow_eq_of_sum_le (x n) hU2 (mem_range.mp hi)).symm
  rw [heq, norm_zero] at hω
  linarith

end Array

end InferenceToolkit
