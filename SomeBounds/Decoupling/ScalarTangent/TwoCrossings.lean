import SomeBounds.Decoupling.ScalarTangent.Localized

/-! The two signs of a displacement after the first crossing. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal

namespace SomeBounds.Decoupling.Products
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m}

/-- The selected factors are one unless the first level has been reached. -/
structure Between (P : Measure Ω) (ℱ : Filtration ℕ m) (B C : Set Ω) (n : ℕ) (s : ℝ)
    (X A : ℕ → Ω → ℝ≥0∞) : Prop where
  predict : Predict P ℱ X A
  small : C ⊆ B
  measurable : MeasurableSet C
  idle : ∀ ω ∉ B, ∀ i < n, X i ω = 1 ∧ A i ω = 1
  low : ∀ ω ∈ C, ENNReal.ofReal (exp (7*s)) ≤ prefixProduct X n ω
  high : ∀ ω ∈ C, prefixProduct A n ω ≤ ENNReal.ofReal (2*exp s)

lemma displacement {B C : Set Ω} {n : ℕ} {s : ℝ} {X A : ℕ → Ω → ℝ≥0∞}
    (hm : MeasurableSet B) (h : Between P ℱ B C n s X A) :
    P.real C ≤ 2 * exp (-6*s) * P.real B := by
  have he := localized h.predict n hm h.measurable h.small h.idle
    (ENNReal.ofReal_ne_top (r := 2*exp s)) h.low h.high
  have hh := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hh
  have eq : 2 * exp (-6*s) * P.real B = P.real B * (2*exp s) / exp (7*s) := by
    rw [show -6*s = s - 7*s by ring,Real.exp_sub]
    ring
  rw [eq,le_div_iff₀ (exp_pos _)]
  exact hh

theorem two_signs {B H J U V : Set Ω} {n : ℕ} {s : ℝ} {X A Y D : ℕ → Ω → ℝ≥0∞}
    {p : Ω → ℝ} (hp : 0 ≤ᵐ[P] p) (hi : Integrable p P)
    (hm : MeasurableSet B)
    (hj : P.real J ≤ 2 * ∫ ω, p ω ∂P)
    (hu : Between P ℱ B U n s X A) (hv : Between P ℱ B V n s Y D)
    (cover : H ⊆ J ∪ {ω | (2 * exp (3*s))⁻¹ ≤ p ω} ∪ (U ∪ V)) :
    P.real H ≤ (2 + 2*exp (3*s)) * (∫ ω, p ω ∂P) +
      4*exp (-6*s) * P.real B := by
  let R := {ω | (2 * exp (3*s))⁻¹ ≤ p ω}
  have hr : P.real R ≤ 2 * exp (3*s) * ∫ ω, p ω ∂P :=
    (inv_mul_le_iff₀ (by positivity : 0 < 2 * exp (3*s))).mp
      (mul_meas_ge_le_integral_of_nonneg hp hi _)
  have h1 := (measureReal_mono cover (measure_ne_top P _)).trans
    (measureReal_union_le (μ := P) (J ∪ R) (U ∪ V))
  have h2 := measureReal_union_le (μ := P) J R
  have h3 := measureReal_union_le (μ := P) U V
  linarith [displacement hm hu,displacement hm hv]

end SomeBounds.Decoupling.Products
end
