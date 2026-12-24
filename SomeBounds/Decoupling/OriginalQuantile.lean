module

public import SomeBounds.Decoupling.SmallOrders

/-!
# Replacing the smaller moment by a quantile

Cut the rth power at the rth power of the original quantile.
This works without convexity at r, and the distribution of the
sum may have an atom at the quantile.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Low
open Rows

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {F : Finset K → (J → I → E) → ℝ} {a : Finset K} {L q : ℝ}

variable {p r α C : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ}

theorem threshold (hr : 0 < r) (hp : r < p) (hf : ∀ x, 0 ≤ f x) (hm : Measurable f)
    (hi : MemLp f (ENNReal.ofReal p) μ) (hc : 0 ≤ C) (hα : 0 < α)
    (hsmall : C^((p/r)⁻¹) * α^(1-(p/r)⁻¹) ≤ 1/2)
    (h : (∫ x, f x ^ p ∂μ) ≤ C * max ((∫ x, f x ^ r ∂μ)^(p/r)) L) :
    let t := quantile μ f α
    α * t^p ≤ (∫ x, f x ^ p ∂μ) ∧
    (∫ x, f x ^ p ∂μ) ≤ C * max (2^(p/r)*t^p) L := by
  let q := p/r
  let H := ∫ x, f x ^ p ∂μ
  let t := quantile μ f α
  have hp0 := hr.trans hp
  have hq : 1 < q := high hr hp
  have hq0 := zero_lt_one.trans hq
  have hn : 0 ≤ H := integral_nonneg fun x => Real.rpow_nonneg (hf x) _
  obtain ⟨ht,htail,hlo⟩ := quantile_bounds hp0 hα hf hi
  refine ⟨?_,?_⟩
  · have hl := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hα.le _) ht) hlo hp0.le
    rwa [Real.mul_rpow (Real.rpow_nonneg hα.le _) ht,Real.rpow_inv_rpow hα.le hp0.ne',
      Real.rpow_inv_rpow hn hp0.ne'] at hl
  rw [mul_max_of_nonneg _ _ hc] at h ⊢
  rcases le_max_iff.mp h with hu|hu
  · apply le_max_of_le_left
    have ht' : 0 ≤ t := ht
    have he (x) : (f x ^ r)^q = f x ^ p := by
      rw [← Real.rpow_mul (hf x),show r*q=p from mul_div_cancel₀ _ hr.ne']
    have hs : {x | t^r < f x ^ r} = {x | t < f x} := by
      ext x
      exact Real.rpow_lt_rpow_iff ht' (hf x) hr
    have hj := cut_mean hq (Real.rpow_nonneg ht' r) (fun x => Real.rpow_nonneg (hf x) r)
      (hm.pow_const r) (power_lp hf hm hi hr hp)
    simp only [he,hs] at hj
    have hmom : 0 ≤ ∫ x, f x ^ r ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hf x) _
    have h₁ := Real.rpow_le_rpow hn hu (inv_nonneg.mpr hq0.le)
    rw [Real.mul_rpow hc (Real.rpow_nonneg hmom _),Real.rpow_rpow_inv hmom hq0.ne'] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hc q⁻¹)
    have h₃ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow measureReal_nonneg htail (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le)))
      (Real.rpow_nonneg hc q⁻¹)
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans hsmall) (Real.rpow_nonneg hn q⁻¹)
    have h₅ : H^q⁻¹ ≤ C^q⁻¹ * (2*t^r) := by
      dsimp only [H,q,t] at *
      linarith only [h₁,h₂,h₄]
    have h₆ := (Real.rpow_inv_le_iff_of_pos hn (by positivity) hq0).mp h₅
    rwa [Real.mul_rpow (Real.rpow_nonneg hc _) (by positivity),
      Real.rpow_inv_rpow hc hq0.ne',Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht' _),
      ← Real.rpow_mul ht', show r*q=p from mul_div_cancel₀ _ hr.ne'] at h₆
  exact le_max_of_le_right hu

/-- The large terms keep their original order of maximization and integration. -/
theorem hoffmann_jorgensen {H : K → (J → I → E) → ℝ}
    (h : Rows.Array ν d p H) (hr : 0 < r) (hr' : r ≤ 1) (hp : r < p)
    (ha : a.Nonempty) (hα : 0 < α)
    (hsmall : (factor (Fintype.card J) (p/r))^((p/r)⁻¹) * α^(1-(p/r)⁻¹) ≤ 1/2)
    (hl : ∀ A : Finset J, A.Nonempty → term ν d p r ha H A ≤ L) :
    let t := quantile (law ν) (row a H) α
    α * t^p ≤ (∫ x, row a H x ^ p ∂law ν) ∧
    (∫ x, row a H x ^ p ∂law ν) ≤ factor (Fintype.card J) (p/r) * max (2^(p/r)*t^p) L := by
  refine threshold hr hp (row_nn h.nn a) (Finset.measurable_fun_sum a fun i _ => h.meas i)
    (h.row_lp a) (zero_le_one.trans (factor_one _ (zero_le_one.trans (high hr hp).le)))
    hα hsmall ?_
  apply rosenthal h hr hr' hp ha
  intro A
  rcases A.eq_empty_or_nonempty with he|hne
  · rw [he,empty_term]
    exact le_max_left _ _
  exact le_max_of_le_right (hl A hne)

end SomeBounds.Decoupling.LargeTerms.Low
end
