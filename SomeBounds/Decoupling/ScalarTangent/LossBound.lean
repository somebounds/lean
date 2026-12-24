import SomeBounds.Decoupling.ScalarTangent.TangentGrowth

/-! Absorb the small conditional probability term, with uniform constants. -/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace SomeBounds.Decoupling.TangentGrowth

lemma absorb {q s : ℝ} (hs : 1 ≤ s) (hq : q ≤ s) :
    (11:ℝ)^q * (4*exp (-6*s)) ≤ 1/2 := by
  have hp : 0 < s := by linarith
  have he : (88:ℝ) ≤ exp 6 := by
    have h : (5/2:ℝ)^6 ≤ (exp 1)^6 := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have a : (11:ℝ)^q * 8 ≤ exp (6*s) := by
    calc
      (11:ℝ)^q * 8 ≤ (11:ℝ)^s * (8:ℝ)^s := by
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq) ?_
          (by norm_num) (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hs
      _ = (88:ℝ)^s := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      _ ≤ (exp 6)^s := Real.rpow_le_rpow (by norm_num) he hp.le
      _ = _ := (Real.exp_mul _ _).symm
  rw [neg_mul,Real.exp_neg]
  have he' : (11:ℝ)^q * (4 * (exp (6*s))⁻¹) = ((11:ℝ)^q * 4) / exp (6*s) := by
    rw [div_eq_mul_inv,mul_assoc]
  rw [he', div_le_iff₀ (exp_pos _)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {M L : Ω → ℝ} {q : ℝ} {Φ : ℝ → ℝ}

/-- Only one growth step is needed. The two maxima live on the same extension. -/
theorem integrated (hq : 0 ≤ q)
    (hm : ∀ x, 0 ≤ M x) (hl : ∀ x, 0 ≤ L x)
    (mm : Measurable M) (ml : Measurable L)
    (ht : ∀ r : ℝ, 0 ≤ r → P.real {x | 10*r < M x} ≤
      (2 + 2*exp (3*max 1 q)) * P.real {x | r < L x} +
      4*exp (-6*max 1 q) * P.real {x | r < M x})
    (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ u, 0 ≤ u → Φ (11*u) ≤ (11:ℝ)^q * Φ u) :
    cost P Φ M ≤ ENNReal.ofReal (2*(2+2*exp (3*max 1 q))*11^q) * cost P Φ L :=
  compare hm hl mm ml (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) < 11)
    (by positivity) (by positivity) ht mono zero growth
    (Real.one_le_rpow (by norm_num) hq) (absorb (le_max_left _ _) (le_max_right _ _))

end SomeBounds.Decoupling.TangentGrowth
end
