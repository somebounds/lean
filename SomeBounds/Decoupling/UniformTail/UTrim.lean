import SomeBounds.Decoupling.UniformTail.UCompare

/-!
# Paying for the exceptional subsets by their fraction
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma fraction {s a z v e t B γ : ℝ} (hs : s ≤ 1) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (ht : 0 < t) (hγ : 0 < γ)
    (hb : s * t^2 ≤ z * v) (hu : v ≤ t^2 + e) (he : e^2 ≤ a * (B*v^2)) :
    2*γ*s ≤ 2*γ*z + γ^2 + B*a := by
  let x := Real.sqrt (B*a)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he' : x^2 = B*a := Real.sq_sqrt (mul_nonneg hB ha)
  have he₁ : e ≤ x*v := by
    have h : e^2 ≤ (x*v)^2 := by rw [mul_pow,he']; linarith only [he]
    exact le_of_sq_le_sq h (mul_nonneg hx hv)
  have hl : s ≤ z+x := by
    rcases le_total 1 x with h|h
    · linarith
    have hl : (1-x)*s * t^2 ≤ z * t^2 := by
      linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_left (hu.trans (add_le_add le_rfl he₁)) hz]
    have hw := le_of_mul_le_mul_right hl (show 0 < t^2 by positivity)
    linarith only [hw,mul_le_mul_of_nonneg_left hs hx]
  linarith only [mul_le_mul_of_nonneg_left hl hγ.le,he',sq_nonneg (x-γ)]

omit [DecidableEq I] in
lemma trim (f : Finset I → ℝ) (t : ℝ) (hk : k ≤ Fintype.card I) :
    moment k 2 f ≤ t^2 + avg k (fun A => if t ≤ |f A| then (f A)^2 else 0) := by
  calc
    _ ≤ avg k (fun A => t^2 + if t ≤ |f A| then (f A)^2 else 0) := by
      refine avg_le fun A _ => ?_
      split
      · exact le_add_of_nonneg_left (sq_nonneg _)
      rename_i h
      rw [add_zero,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (lt_of_not_ge h).le _
    _ = _ := by rw [avg_add,avg_const hk]

end SomeBounds.Decoupling.UniformTail
end
