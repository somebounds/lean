import SomeBounds.Decoupling.ScalarTangent.ScalarTangent

/-!
# A single constant for every real order at least one
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace SomeBounds.Decoupling.Travel
open Products SmallTail TangentGrowth

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D Y : ℕ → Ω → ℝ}
  {κ : ℕ → Set ℝ → Ω → ℝ≥0∞} {p : ℝ}

def universal : ℝ := 33 * 44 * exp 3

lemma exponential_cost (hp : 1 ≤ p) :
    33 * (44:ℝ)^p * exp (3*max 1 p) ≤ universal^p := by
  rw [max_eq_right hp,universal,Real.exp_mul,Real.mul_rpow (by norm_num) (exp_pos _).le,
    Real.mul_rpow (by norm_num) (by norm_num)]
  have hc : (33:ℝ) ≤ 33^p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 33 by norm_num) hp
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

lemma moment_repr (hd : ∀ i, Measurable (D i)) (P : Measure Ω) (n : ℕ) (hp : 0 < p) :
    eLpNorm (path D n) (ENNReal.ofReal p) P =
      cost P (fun x => x^p) (last D n) ^ p⁻¹ := by
  have hm : Measurable (path D n) :=
    Finset.measurable_fun_sum _ fun i _ => hd i
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,one_div]
  unfold cost last
  simp only [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

theorem uniform_moment [IsProbabilityMeasure P] (r : Rectangles P ℱ D Y κ) (n : ℕ)
    (hp : 1 ≤ p) :
    eLpNorm (path D n) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal universal * eLpNorm (path Y n) (ENNReal.ofReal p) P := by
  have hp0 := zero_lt_one.trans_le hp
  have hm : MonotoneOn (fun x : ℝ => x^p) (Ici 0) :=
    fun _ hx _ _ h => Real.rpow_le_rpow hx h hp0.le
  have hh := controlled r n hp0.le hm (Real.zero_rpow hp0.ne') (fun c ha u hb =>
    (Real.mul_rpow (show 0 ≤ c by linarith) hb).le)
  have he := hh.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exponential_cost hp)) _)
  have hn : 0 ≤ universal := by unfold universal; positivity
  have hi := inv_nonneg.mpr hp0.le
  rw [moment_repr (fun i => (r.md i).mono (ℱ.le _) le_rfl) P n hp0,
    moment_repr r.my P n hp0]
  have hu := ENNReal.rpow_le_rpow he hi
  rwa [← ENNReal.ofReal_rpow_of_nonneg hn hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hi,
    ENNReal.rpow_rpow_inv hp0.ne'] at hu

end SomeBounds.Decoupling.Travel
end
