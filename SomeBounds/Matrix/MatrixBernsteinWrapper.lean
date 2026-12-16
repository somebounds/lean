import SomeBounds.Vendor.SLT.RMT.MatBern
import Mathlib.Analysis.Matrix.MeasurableSpace

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace MatrixBernstein

/-- Two-sided operator-norm Matrix Bernstein inequality for independent, mean-zero,
a.s. symmetric and bounded `p × p` real random matrices, valid for all `p, n : ℕ`. -/
theorem matrixBernstein_twoSided {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p n : ℕ}
    (X : Fin n → Ω → Matrix (Fin p) (Fin p) ℝ) (b v t : ℝ)
    (hb : 0 < b) (ht : 0 < t)
    (h_indep : iIndepFun X μ)
    (h_int : ∀ i, Integrable (X i) μ)
    (h_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (h_bound : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian ∧ ‖X i ω‖ ≤ b)
    (h_var : ‖∑ i, ∫ ω, X i ω * X i ω ∂μ‖ ≤ v) :
    μ.real {ω | t ≤ ‖∑ i, X i ω‖} ≤
      2 * (p : ℝ) * Real.exp (-(t ^ 2) / (2 * (v + b * t / 3))) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h_empty : {ω | t ≤ ‖∑ i, X i ω‖} = ∅ := by
      ext ω
      have hzero : (∑ i, X i ω : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
      simp [hzero, not_le.mpr ht]
    simp [h_empty]
  · have h_indep' : RMT.MatrixBernsteinIndependent X μ := by
      unfold RMT.MatrixBernsteinIndependent
      change @iIndepFun Ω (Fin n) _ (fun _ => Matrix (Fin p) (Fin p) ℝ)
        (fun _ => borel _) X μ
      have hfun :
          (fun _ : Fin n => (inferInstance : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ))) =
            fun _ => borel _ :=
        funext fun _ => BorelSpace.measurable_eq
      rw [← hfun]
      exact h_indep
    have h_symm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian := fun i =>
      (h_bound i).mono fun _ hω => hω.1
    have h_norm : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b := fun i =>
      (h_bound i).mono fun _ hω => hω.2
    have h_sq_int : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ := by
      intro i
      have hmeas : AEStronglyMeasurable (fun ω => (X i ω) ^ 2) μ :=
        (continuous_pow 2).comp_aestronglyMeasurable (h_int i).aestronglyMeasurable
      refine Integrable.of_bound hmeas (b ^ 2) ?_
      filter_upwards [h_norm i] with ω hω
      calc
        ‖(X i ω) ^ 2‖ = ‖X i ω * X i ω‖ := by rw [pow_two]
        _ ≤ ‖X i ω‖ * ‖X i ω‖ := norm_mul_le _ _
        _ ≤ b * b := mul_le_mul hω hω (norm_nonneg _) hb.le
        _ = b ^ 2 := by rw [pow_two]
    have h_hdp :=
      RMT.matrix_bernstein_inequality_hdp_all X μ b hp h_indep' h_int h_sq_int
        h_mean h_symm h_norm t ht.le
    have h_lhs :
        μ.real {ω | t ≤ ‖∑ i, X i ω‖} =
          (μ {ω | ‖RMT.matrixBernsteinSum X ω‖ ≥ t}).toReal := rfl
    rw [h_lhs]
    refine h_hdp.trans ?_
    unfold RMT.matrixBernsteinTailBound
    have hσ_nonneg : 0 ≤ RMT.matrixBernsteinVarianceProxy μ X :=
      RMT.matrixBernsteinVarianceProxy_nonneg μ X
    have hσ_le : RMT.matrixBernsteinVarianceProxy μ X ≤ v := by
      simpa only [RMT.matrixBernsteinVarianceProxy, RMT.matrixBernsteinVarianceMatrix,
        pow_two] using h_var
    have hden_pos : 0 < RMT.matrixBernsteinVarianceProxy μ X + b * t / 3 := by positivity
    have hden_le :
        RMT.matrixBernsteinVarianceProxy μ X + b * t / 3 ≤ v + b * t / 3 := by linarith
    have hexp_le :
        -(t ^ 2 / 2) / (RMT.matrixBernsteinVarianceProxy μ X + b * t / 3) ≤
          -(t ^ 2) / (2 * (v + b * t / 3)) := by
      have hdiv :
          (t ^ 2 / 2) / (v + b * t / 3) ≤
            (t ^ 2 / 2) / (RMT.matrixBernsteinVarianceProxy μ X + b * t / 3) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      calc
        -(t ^ 2 / 2) / (RMT.matrixBernsteinVarianceProxy μ X + b * t / 3)
            = -((t ^ 2 / 2) / (RMT.matrixBernsteinVarianceProxy μ X + b * t / 3)) := by ring
        _ ≤ -((t ^ 2 / 2) / (v + b * t / 3)) := neg_le_neg hdiv
        _ = -(t ^ 2) / (2 * (v + b * t / 3)) := by rw [div_div]; ring
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

end MatrixBernstein
