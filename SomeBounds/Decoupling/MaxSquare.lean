import SomeBounds.Decoupling.Orthogonal
import SomeBounds.Decoupling.Records

/-! Compare the running maximum with the square function. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter MartingaleConcentration
open scoped ENNReal
namespace SomeBounds.Decoupling.Burkholder

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ} {p : ℝ} {n : ℕ}

/-- The two factors are c and pc/(p−1), with c = max(p−1,1/(p−1)). -/
theorem maximum_square (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    lpNorm (squareFn M n) (ENNReal.ofReal p) μ ≤ ratio p * lpNorm (maxNorm M n) (ENNReal.ofReal p) μ ∧
    lpNorm (maxNorm M n) (ENNReal.ofReal p) μ ≤
      p/(p-1) * ratio p * lpNorm (squareFn M n) (ENNReal.ofReal p) μ := by
  have h := square_terminal hp hM hm hL
  have he := lpNorm_mono_real (records_lp hp hM hL le_rfl) (last_le M n)
  have hc := zero_le_one.trans (ratio_ge hp)
  refine ⟨h.2.1.trans (mul_le_mul_of_nonneg_left he hc), (doob_lp hp hM hL).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2.2 (div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)).le

lemma orthogonal_moment (μ : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) (p : ℝ) :
    (∫ ω, ‖orthogonalPath M n ω‖ ^ p ∂μ) = ∫ ω, variation M n ω ^ (p/2) ∂μ := by
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have h : ‖orthogonalPath M n ω‖ = √(variation M n ω) := congrFun (norm_orthogonal M n) ω
  have hv : 0 ≤ variation M n ω := by unfold variation; positivity
  dsimp only
  rw [h,Real.sqrt_eq_rpow,← Real.rpow_mul hv,show 1/(2:ℝ)*p=p/2 by ring]

lemma square_moment (hp : 1 < p) (hM : Martingale M ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, ‖M n ω‖ ^ p ∂μ) ≤ ratio p ^ p * (∫ ω, variation M n ω ^ (p/2) ∂μ) := by
  have hY := orthogonal_martingale hM
  have hz : orthogonalPath M 0 =ᵐ[μ] 0 := by simp [orthogonalPath, partialSums]
  have a := differential hp hM hY hm hz (fun i _ ↦
    ae_of_all _ fun ω ↦ (equal_steps M i ω).le) hL
  have b := moment hp hY hM hz hm (fun i _ ↦
    ae_of_all _ fun ω ↦ (equal_steps M i ω).ge) a.1
  rwa [orthogonal_moment] at b

end SomeBounds.Decoupling.Burkholder
end
