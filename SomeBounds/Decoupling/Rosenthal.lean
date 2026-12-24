import SomeBounds.Decoupling.MaxSquare
import SomeBounds.Decoupling.PredictableSum

/-! Rosenthal's martingale bound via the realized variation. -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset MartingaleConcentration
open scoped ENNReal
namespace SomeBounds.Decoupling.Burkholder

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ} {p : ℝ} {n : ℕ}

def jumpSq (M : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) := (M (i+1) ω - M i ω)^2

def predictableVariation (μ : Measure Ω) (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) := ∑ i ∈ range n, μ[jumpSq M i | ℱ i] ω

def jumpMoment (μ : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) (p : ℝ) :=
  ∑ i ∈ range n, ∫ ω, |M (i+1) ω - M i ω| ^ p ∂μ

lemma sq_power (x p : ℝ) : (x^2) ^ (p/2) = |x| ^ p := by
  rw [← sq_abs x,← Real.rpow_two,← Real.rpow_mul (abs_nonneg x),show (2:ℝ)*(p/2)=p by ring]

omit [IsFiniteMeasure μ] in
lemma square_meas (hM : Martingale M ℱ μ) (i : ℕ) :
    Measurable[ℱ (i+1)] (jumpSq M i) := by
  have h := (hM.stronglyMeasurable (i+1)).sub
    ((hM.stronglyMeasurable i).mono (ℱ.mono i.le_succ))
  exact h.measurable.pow_const 2

lemma square_lp (hp : 2 ≤ p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) (i : ℕ) (hi : i < n) :
    MemLp (jumpSq M i) (ENNReal.ofReal (p/2)) μ := by
  have hp' : 1 < p := by linarith
  have hq : 0 < p/2 := by linarith
  have m := ((square_meas hM i).mono (ℱ.le _) le_rfl).aestronglyMeasurable (μ := μ)
  rw [← integrable_norm_rpow_iff m (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top]
  have a := (lp_past hp' hM hL hi).sub (lp_past hp' hM hL hi.le)
  simpa only [Real.norm_eq_abs,Pi.sub_apply,ENNReal.toReal_ofReal hq.le,
    jumpSq,abs_of_nonneg (sq_nonneg (_ : ℝ)),sq_power] using real_power hp' a

lemma predictable_ae (μ : Measure Ω) (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ) (n : ℕ) :
    total (predicted μ ℱ (jumpSq M)) n =ᵐ[μ] predictableVariation μ ℱ M n := by
  have hx : ∀ i ω, 0 ≤ jumpSq M i ω := fun _ _ ↦ sq_nonneg _
  filter_upwards [ae_all_iff.mpr (prediction_eq ℱ μ hx)] with ω h
  exact Finset.sum_congr rfl fun i _ ↦ h i

def rosenthalCost (μ : Measure Ω) (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (n : ℕ) (p : ℝ) :=
  (charge (p/2))^(p/2) * (∫ ω, predictableVariation μ ℱ M n ω ^ (p/2) ∂μ) +
    (p/2) * charge (p/2) * jumpMoment μ M n p

lemma predicted_moment (μ : Measure Ω) (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (n : ℕ) (p : ℝ) :
    (∫ ω, total (predicted μ ℱ (jumpSq M)) n ω ^ (p/2) ∂μ) =
      (∫ ω, predictableVariation μ ℱ M n ω ^ (p/2) ∂μ) := by
  apply integral_congr_ae
  filter_upwards [predictable_ae μ ℱ M n] with ω he
  rw [he]

lemma variation_moment (hp : 2 ≤ p) (hM : Martingale M ℱ μ)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, variation M n ω ^ (p/2) ∂μ) ≤ rosenthalCost μ ℱ M n p := by
  have hx : ∀ i ω, 0 ≤ jumpSq M i ω := fun _ _ ↦ sq_nonneg _
  have h := adapted_sum (by linarith : 1 ≤ p/2) hx (square_meas hM) (square_lp hp hM hL)
  rw [predicted_moment] at h
  simpa only [rosenthalCost,jumpMoment,total,jumpSq,variation,sq_power] using h

theorem rosenthal_terminal (hp : 2 ≤ p) (hM : Martingale M ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, ‖M n ω‖ ^ p ∂μ) ≤ ratio p ^ p * rosenthalCost μ ℱ M n p := by
  have ht : 1 < p := by linarith
  exact (square_moment ht hM hm hL).trans
    (mul_le_mul_of_nonneg_left (variation_moment hp hM hL)
      (Real.rpow_nonneg (zero_le_one.trans (ratio_ge ht)) p))

theorem rosenthal (hp : 2 ≤ p) (hM : Martingale M ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, maxNorm M n ω ^ p ∂μ) ≤ p ^ p * rosenthalCost μ ℱ M n p := by
  have ht : 1 < p := by linarith
  have hq := div_pos (zero_lt_one.trans ht) (sub_pos.mpr ht)
  refine (doob_moment ht hM hL).trans
    ((mul_le_mul_of_nonneg_left (rosenthal_terminal hp hM hm hL)
    (Real.rpow_nonneg hq.le p)).trans_eq ?_)
  rw [← mul_assoc,ratio_high hp,← Real.mul_rpow hq.le (sub_pos.mpr ht).le,
    div_mul_cancel₀ _ (sub_pos.mpr ht).ne']

end SomeBounds.Decoupling.Burkholder
end
