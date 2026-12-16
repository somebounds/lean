import Mathlib
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset MeasureTheory ProbabilityTheory Real

namespace ChernoffLowerTail

private theorem exp_neg_quadratic {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply (div_le_iff₀ (exp_pos _)).mpr
  have hpos : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  calc
    (1 : ℝ) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
    _ ≤ (1 - x + x ^ 2 / 2) * exp x :=
      mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) hpos

/-- Multiplicative Chernoff lower tail for finite sums of independent [0,1]-valued variables. -/
theorem lowerTail {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (ind : iIndepFun X P)
    (meas : ∀ j, AEMeasurable (X j) P) (unit : ∀ j, ∀ᵐ x ∂P, X j x ∈ Set.Icc (0:ℝ) 1)
    (s : Finset ι) (δ : ℝ) (hδ : 0 < δ) :
    let m := ∑ j ∈ s, ∫ x, X j x ∂P
    P.real {x | (∑ j ∈ s, X j x) ≤ (1-δ)*m} ≤ Real.exp (-δ^2*m/2) := by
  classical
  let m := ∑ j ∈ s, ∫ ω, X j ω ∂P
  let k := -δ + δ ^ 2 / 2
  have mg (j : ι) : mgf (X j) P (-δ) ≤ exp (k * ∫ ω, X j ω ∂P) := by
    have ix := Integrable.of_mem_Icc 0 1 (meas j) (unit j)
    have hi := integrable_exp_mul_of_mem_Icc (t := -δ) (meas j) (unit j)
    calc
      mgf (X j) P (-δ) ≤ ∫ ω, 1 + k * X j ω ∂P := by
        apply integral_mono_ae hi ((integrable_const 1).add (ix.const_mul k))
        filter_upwards [unit j] with ω h
        have sq_le : (X j ω) ^ 2 ≤ X j ω := by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
        have q := exp_neg_quadratic (mul_nonneg hδ.le h.1)
        rw [← neg_mul] at q
        exact q.trans (by dsimp [k]; nlinarith [mul_le_mul_of_nonneg_left sq_le (sq_nonneg δ)])
      _ = 1 + k * (∫ ω, X j ω ∂P) := by
        rw [integral_add (integrable_const 1) (ix.const_mul k),integral_const_mul]; simp
      _ ≤ exp (k * ∫ ω, X j ω ∂P) := by linarith [add_one_le_exp (k * ∫ ω, X j ω ∂P)]
  have sum_bound : ∀ᵐ ω ∂P, (∑ j ∈ s, X j) ω ∈ Set.Icc (0:ℝ) (s.card:ℝ) := by
    filter_upwards [ae_all_iff.mpr unit] with ω hu
    rw [Set.mem_Icc,Finset.sum_apply]
    exact ⟨sum_nonneg fun j _ => (hu j).1,by simpa using sum_le_sum (s:=s) (fun j _ => (hu j).2)⟩
  have it := integrable_exp_mul_of_mem_Icc (t := -δ) (s.aemeasurable_sum fun i _ => meas i) sum_bound
  have tail := measure_le_le_exp_mul_mgf (μ:=P) (X:=∑ j ∈ s, X j) ((1-δ)*m) (neg_nonpos.mpr hδ.le) it
  calc
    P.real {ω | (∑ j ∈ s, X j ω) ≤ (1-δ)*m} ≤
        P.real {ω | (∑ j ∈ s, X j) ω ≤ (1-δ)*m} := by
      exact measureReal_mono fun ω h => by
        change (∑ j ∈ s, X j) ω ≤ _
        rw [Finset.sum_apply]
        exact h
    _ ≤ exp (-(-δ) * ((1-δ)*m)) * mgf (∑ j ∈ s, X j) P (-δ) := tail
    _ ≤ exp (-(-δ) * ((1-δ)*m)) * (∏ j ∈ s, exp (k * ∫ ω, X j ω ∂P)) := by
      rw [ind.mgf_sum₀ meas s]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => mgf_nonneg) fun j _ => mg j) (exp_pos _).le
    _ = exp (-δ^2*m/2) := by
      rw [← exp_sum,← mul_sum,← exp_add]
      congr 1
      change _ + k*m = _
      dsimp only [k]
      ring

end ChernoffLowerTail
