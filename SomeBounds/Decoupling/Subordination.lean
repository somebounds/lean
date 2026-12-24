import SomeBounds.Decoupling.PotentialMean

/-! Burkholder's inequality for Hilbert martingales starting at zero. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace SomeBounds.Decoupling.Burkholder

variable {Ω E F : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℝ}

omit [IsFiniteMeasure μ] in
lemma root_bound {X : Ω → E} {Y : Ω → F} {c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (hx : AEStronglyMeasurable X μ) (hy : AEStronglyMeasurable Y μ)
    (h : (∫ ω, ‖Y ω‖^p ∂μ) ≤ c^p * (∫ ω, ‖X ω‖^p ∂μ)) :
    lpNorm Y (ENNReal.ofReal p) μ ≤ c * lpNorm X (ENNReal.ofReal p) μ := by
  have h₀ := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal h₀ ENNReal.ofReal_ne_top hy,
    lpNorm_eq_integral_norm_rpow_toReal h₀ ENNReal.ofReal_ne_top hx, ENNReal.toReal_ofReal hp.le]
  refine (Real.rpow_le_rpow (integral_nonneg fun ω ↦ by positivity) h (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun ω ↦ by positivity),
    Real.rpow_rpow_inv hc hp.ne']

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {M : ℕ → Ω → E} {N : ℕ → Ω → F} {n : ℕ}

theorem moment (hp : 1 < p) (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hn : N 0 =ᵐ[μ] 0) (hs : Subordinate μ M N n)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    (∫ ω, ‖N n ω‖ ^ p ∂μ) ≤ ratio p ^ p * (∫ ω, ‖M n ω‖ ^ p ∂μ) := by
  have hY := (moments hp hM hN hn hs hL n le_rfl).2
  have a := real_power hp hY
  have b := (real_power hp hL).const_mul (ratio p ^ p)
  have c := (integrable_potential hp hL hY).const_mul (scale p)
  have hr := zero_le_one.trans (ratio_ge hp)
  have le := integral_mono (a.sub b) c fun ω ↦ by
    simpa only [Pi.sub_apply,Real.mul_rpow hr (norm_nonneg _)] using
      majorize hp (norm_nonneg (M n ω)) (norm_nonneg (N n ω))
  rw [integral_sub' a b,integral_const_mul,integral_const_mul] at le
  exact sub_nonpos.mp (le.trans (mul_nonpos_of_nonneg_of_nonpos (scale_pos hp).le
    (mean hp hM hN hm hn hs hL)))

/-- The two martingales may take values in different real Hilbert spaces. -/
theorem differential (hp : 1 < p) (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hm : M 0 =ᵐ[μ] 0) (hn : N 0 =ᵐ[μ] 0) (hs : Subordinate μ M N n)
    (hL : MemLp (M n) (ENNReal.ofReal p) μ) :
    MemLp (N n) (ENNReal.ofReal p) μ ∧
    lpNorm (N n) (ENNReal.ofReal p) μ ≤ max (p-1) (p-1)⁻¹ * lpNorm (M n) (ENNReal.ofReal p) μ := by
  have hY := (moments hp hM hN hn hs hL n le_rfl).2
  exact ⟨hY,root_bound (zero_lt_one.trans hp) (zero_le_one.trans (ratio_ge hp))
    hL.aestronglyMeasurable hY.aestronglyMeasurable (moment hp hM hN hm hn hs hL)⟩

end SomeBounds.Decoupling.Burkholder
end
