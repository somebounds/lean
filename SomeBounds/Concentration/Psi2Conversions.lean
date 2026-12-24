import SomeBounds.Chaining.GenericChaining.Tail
import SomeBounds.Vendor.SLT.HansonWright

/-!
# Shared Orlicz ψ₂ and sub-Gaussian MGF conversions

Two-way conversions between the exponential-square Orlicz condition
`GenericChaining.HasPsi2Bound` and Mathlib's `ProbabilityTheory.HasSubgaussianMGF`,
including the zero-scale case. Factored as a small leaf over
`SomeBounds.Chaining.GenericChaining.Tail` and `SomeBounds.Vendor.SLT.HansonWright`
in the existing `DirksenMoments` namespace so both `SomeBounds.Concentration.GaussianPsi2`
and `SomeBounds.Chaining.DirksenMoments` share one proof with identical kernel constant
names, zero wrapper aliases, zero namespace ambiguity, and without pulling the quadratic
chaining development into concentration bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset GenericChaining
open scoped NNReal

namespace DirksenMoments

/-- Young's inequality splits the exponential in the Taylor remainder
between the two squared factors. -/
private lemma exp_product (a z : ℝ) :
    exp (a * z) ≤ 1 + a * z + 2 * a^2 * exp (a^2 / 2) * exp (z^2) := by
  have ht (x : ℝ) : |exp x - (1 + x)| ≤ x ^ 2 * exp |x| := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
    rw [sum_range_succ, sum_range_one] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hz : z^2 ≤ 2 * exp (z^2 / 2) := by linarith [add_one_le_exp (z^2/2)]
  have ha : |a * z| ≤ a^2 / 2 + z^2 / 2 := abs_le.mpr (by
    constructor <;> nlinarith [sq_nonneg (a + z), sq_nonneg (a - z)])
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans ((ht _).trans ?_)
  rw [mul_pow]
  calc
    _ ≤ a^2 * (2 * exp (z^2/2)) * exp (a^2/2 + z^2/2) := by gcongr
    _ = _ := by
      rw [exp_add, show exp (z^2) = exp (z^2/2) * exp (z^2/2) by rw [← exp_add, add_halves]]
      ring

/-- Forward conversion from an Orlicz exponential-square bound `HasPsi2Bound P X L`
(for measurable centered `X`) to Mathlib's `HasSubgaussianMGF` with variance proxy `9 * L ^ 2`. -/
lemma mgf_of_psi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {L : ℝ} (hm : Measurable X)
    (hz : ∫ ω, X ω ∂P = 0) (h : HasPsi2Bound P X L) :
    HasSubgaussianMGF X ⟨9 * L ^ 2, by positivity⟩ P := by
  rcases h.1.eq_or_lt with hL | hL
  · subst L
    have he (t : ℝ) : (fun ω ↦ exp (t * X ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [h.2.1 rfl] with ω hω
      simp [hω]
    refine ⟨fun t ↦ (integrable_const _).congr (he t).symm, fun t ↦ ?_⟩
    change ∫ ω, exp (t * X ω) ∂P ≤ exp (9 * (0 : ℝ)^2 * t^2 / 2)
    rw [integral_congr_ae (he t)]
    simp
  obtain ⟨hi, hb⟩ := h.2.2 hL
  have hx : Integrable X P := by
    refine (hi.const_mul L).mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, show |X ω| = L * |X ω / L| by
      rw [abs_div, abs_of_pos hL, mul_div_cancel₀ _ hL.ne']]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    nlinarith [add_one_le_exp ((X ω / L)^2), sq_abs (X ω / L), sq_nonneg (|X ω / L| - 1)]
  suffices ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) P ∧
      mgf X P t ≤ exp (9 * L ^ 2 * t ^ 2 / 2) from ⟨fun t ↦ (this t).1, fun t ↦ (this t).2⟩
  intro t
  let r := (t * L)^2
  have hr : 0 ≤ r := sq_nonneg _
  let b := 2 * r * exp (r / 2)
  have hlin : Integrable (fun ω ↦ 1 + t * X ω) P := (integrable_const _).add (hx.const_mul t)
  have hg : Integrable (fun ω ↦ 1 + t * X ω + b * exp ((X ω / L)^2)) P :=
    hlin.add (hi.const_mul b)
  have hu (ω : Ω) : exp (t * X ω) ≤ 1 + t * X ω + b * exp ((X ω / L)^2) := by
    simpa only [mul_assoc t L, mul_div_cancel₀ _ hL.ne'] using exp_product (t * L) (X ω / L)
  have he : Integrable (fun ω ↦ exp (t * X ω)) P :=
    hg.mono' (by fun_prop) (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_exp]; exact hu ω)
  refine ⟨he, (integral_mono he hg hu).trans ?_⟩
  rw [integral_add hlin (hi.const_mul b), integral_add (integrable_const _) (hx.const_mul t),
    integral_const_mul, integral_const_mul, hz, integral_const, probReal_univ, one_smul,
    mul_zero, add_zero]
  have hr' : 9 * L ^ 2 * t ^ 2 / 2 = 4 * r + r / 2 := by unfold r; ring
  rw [hr', exp_add]
  calc
    _ ≤ 1 + b * 2 := by have : 0 ≤ b := by unfold b; positivity
                        gcongr
    _ ≤ (4 * r + 1) * exp (r / 2) := by unfold b; linarith [Real.one_le_exp (by positivity : 0 ≤ r/2)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

/-- Positive-scale converse from `HasSubgaussianMGF` (proxy `≤ 9 * M ^ 2`) to `HasPsi2Bound`
at Orlicz scale `12 * M`. -/
lemma psi_of_mgf_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF S c P)
    {M : ℝ} (hM : 0 < M) (hc : (c : ℝ) ≤ 9 * M ^ 2) :
    HasPsi2Bound P S (12 * M) := by
  refine ⟨by positivity, fun h0 ↦ by linarith, fun _ ↦ ?_⟩
  let θ : ℝ := (12 * M)⁻¹ ^ 2
  let C0 : ℝ := 9 * M ^ 2
  have hθ : 0 ≤ θ := sq_nonneg _
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hθC0 : θ * C0 = (1 / 16 : ℝ) := by
    dsimp [θ, C0]
    field_simp [ne_of_gt hM]
    ring
  have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hθ_small : θ * C0 * Real.exp 1 < 1 := by
    rw [hθC0]
    linarith
  have hfun_eq :
      (fun ω ↦ Real.exp ((S ω / (12 * M)) ^ 2)) =
        (fun ω ↦ Real.exp (θ * S ω ^ 2)) := by
    funext ω
    congr 1
    dsimp [θ]
    rw [div_eq_mul_inv, mul_pow]
    ring
  rw [hfun_eq]
  refine ⟨HansonWright.integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le h hθ hC0 hc hθ_small, ?_⟩
  have htail :=
    HansonWright.integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le
      h hθ hC0 hc hθ_small
  rw [hθC0] at htail
  have hden_pos : 0 < 1 - (1 / 16 : ℝ) * Real.exp 1 := by linarith
  have htail_le_one :
      Real.exp 1 * ((1 / 16 : ℝ) * Real.exp 1 * (1 - (1 / 16 : ℝ) * Real.exp 1)⁻¹) ≤ 1 := by
    have heq :
        Real.exp 1 * ((1 / 16 : ℝ) * Real.exp 1 * (1 - (1 / 16 : ℝ) * Real.exp 1)⁻¹) =
          ((Real.exp 1) ^ 2 / 16) / (1 - (1 / 16 : ℝ) * Real.exp 1) := by
      rw [div_eq_mul_inv]
      ring
    rw [heq, div_le_one hden_pos]
    nlinarith [hexp1_pos, hexp1_lt3]
  linarith [htail, htail_le_one]

/-- General converse from `HasSubgaussianMGF` (proxy `≤ 9 * L ^ 2`, including `L = 0`)
to `HasPsi2Bound` at Orlicz scale `12 * L`. -/
lemma psi_of_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {L : ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c P) (hL : 0 ≤ L) (hc : (c : ℝ) ≤ 9 * L ^ 2) :
    HasPsi2Bound P X (12 * L) := by
  rcases hL.eq_or_lt with he | hp
  · subst L
    have hz : c = 0 := NNReal.coe_eq_zero.mp (le_antisymm (by simpa using hc) c.2)
    subst c
    rw [mul_zero]
    exact ⟨le_rfl, fun _ ↦ h.ae_eq_zero_of_hasSubgaussianMGF_zero, fun e ↦ (lt_irrefl _ e).elim⟩
  exact psi_of_mgf_pos h hp hc

end DirksenMoments
